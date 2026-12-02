// Modified in AntiZip (2026, azwosile) — derivative of Henglie/Evihcra (Apache-2.0).
// Evihcra's deliberately inefficient, standards-compatible encoding core.
#include "stream.hpp"
#include <mbedtls/sha256.h>
#include <cmath>
#include <tuple>
#include <unordered_map>

namespace evihcra {
void Control::check() const {
    if (cancelled && cancelled->load())
        throw Error("cancelled");
}
std::string utf8(const fs::path &p) {
    return p.generic_u8string();
}
std::uint32_t crc32(const Bytes &data) {
    Checksums s;
    s.update(data.data(), data.size());
    return s.crc32();
}
std::uint32_t adler32(const Bytes &data) {
    Checksums s;
    s.update(data.data(), data.size());
    return s.adler32();
}
namespace {
struct Code {
    unsigned value = 0, size = 0;
};
std::vector<Code> codes(const std::vector<unsigned> &lengths) {
    std::array<unsigned, 16> counts{}, next{};
    for (auto n : lengths)
        if (n)
            ++counts.at(n);
    unsigned code = 0;
    for (unsigned n = 1; n <= 15; ++n) {
        code = (code + counts[n - 1]) << 1;
        next[n] = code;
    }
    std::vector<Code> result;
    for (auto n : lengths) {
        unsigned value = n ? next[n]++ : 0, reversed = 0;
        for (unsigned j = 0; j < n; ++j) {
            reversed = (reversed << 1) | (value & 1);
            value >>= 1;
        }
        result.push_back({reversed, n});
    }
    return result;
}
class VectorSink final : public Sink {
  public:
    Bytes data;
    void write(const std::uint8_t *p, std::size_t n) override {
        data.insert(data.end(), p, p + n);
    }
};
class MemorySource final : public Source {
  public:
    explicit MemorySource(const Bytes &bytes) : data_(bytes) {}
    std::size_t read(std::uint8_t *destination, std::size_t capacity) override {
        auto n = std::min(capacity, data_.size() - offset_);
        if (n)
            std::memcpy(destination, data_.data() + offset_, n);
        offset_ += n;
        return n;
    }

  private:
    const Bytes &data_;
    std::size_t offset_ = 0;
};
class BitWriter {
  public:
    explicit BitWriter(Sink &output) : output_(output) {}
    void put(std::uint32_t value, unsigned bits) {
        buffer_ |= static_cast<std::uint64_t>(value) << count_;
        count_ += bits;
        while (count_ >= 8) {
            emit(static_cast<std::uint8_t>(buffer_));
            buffer_ >>= 8;
            count_ -= 8;
        }
    }
    void put(Code code) {
        put(code.value, code.size);
    }
    void bitstring(const Bytes &bytes, unsigned bits) {
        unsigned at = 0;
        while (bits >= 32) {
            std::uint32_t value = 0;
            // DEFLATE transports little-endian bit fields, including on big-endian hosts.
            value = static_cast<std::uint32_t>(bytes[at]) |
                    (static_cast<std::uint32_t>(bytes[at + 1]) << 8) |
                    (static_cast<std::uint32_t>(bytes[at + 2]) << 16) |
                    (static_cast<std::uint32_t>(bytes[at + 3]) << 24);
            put(value, 32);
            at += 4;
            bits -= 32;
        }
        while (bits >= 8) {
            put(bytes[at++], 8);
            bits -= 8;
        }
        if (bits)
            put(bytes[at] & ((1u << bits) - 1), bits);
    }
    std::uint64_t finish() {
        if (count_) {
            emit(static_cast<std::uint8_t>(buffer_));
            count_ = 0;
            buffer_ = 0;
        }
        flush();
        return bytes_;
    }

  private:
    void emit(std::uint8_t byte) {
        data_[used_++] = byte;
        if (used_ == data_.size())
            flush();
    }
    void flush() {
        if (used_) {
            output_.write(data_.data(), used_);
            bytes_ = add64(bytes_, used_);
            used_ = 0;
        }
    }
    Sink &output_;
    std::array<std::uint8_t, StreamBufferSize> data_{};
    std::size_t used_ = 0;
    std::uint64_t buffer_ = 0, bytes_ = 0;
    unsigned count_ = 0;
};
std::uint64_t kraft(const std::vector<unsigned> &lengths, unsigned depth) {
    std::uint64_t sum = 0;
    for (auto n : lengths)
        if (n)
            sum += 1ull << (depth - n);
    return sum;
}
struct Book {
    std::vector<unsigned> lengths, distances{1}, cl;
    std::vector<Code> literals, meta;
    unsigned overhead = 0, header_bits = 0;
    Bytes header;
    Book(unsigned width, bool fat) : lengths(256, width), cl(19, 5) {
        if (fat) {
            // The widest RFC 1951 dynamic header around one literal: all 286
            // literal/length and 30 distance code lengths use the 7-bit maximum
            // code-length code (only unused repeat symbols 16-18 are short), and
            // end-of-block also gets a 15-bit code. Every code stays complete.
            lengths.push_back(15);
            const unsigned room = 32768 - 257;
            for (unsigned n = 1; n <= 15; ++n)
                if (room & (1u << (15 - n)))
                    lengths.push_back(n);
            lengths.resize(286, 0);
            distances.assign(30, 5);
            distances[0] = distances[1] = 4;
            std::fill(cl.begin(), cl.begin() + 16, 7);
            cl[16] = 1;
            cl[17] = 2;
            cl[18] = 3;
            if (width != 15 || kraft(distances, 15) != 32768)
                throw Error("internal");
        } else {
            lengths.push_back(1);
            for (unsigned i = 2; i < width - 7; ++i)
                lengths.push_back(i);
            std::fill(cl.begin(), cl.begin() + 13, 4);
        }
        if (kraft(lengths, 15) != 32768 || kraft(cl, 7) != 128)
            throw Error("internal");
        literals = codes(lengths);
        meta = codes(cl);
        overhead = 3 + 5 + 5 + 4 + 19 * 3 + lengths[256];
        for (auto n : lengths)
            overhead += meta[n].size;
        for (auto n : distances)
            overhead += meta[n].size;
        // BFINAL is emitted separately; the remaining header is identical for
        // every real block and can be copied without re-encoding the table.
        VectorSink sink;
        BitWriter writer(sink);
        writer.put(2, 2);
        writer.put(static_cast<unsigned>(lengths.size() - 257), 5);
        writer.put(static_cast<unsigned>(distances.size() - 1), 5);
        writer.put(15, 4);
        constexpr unsigned order[] = {16, 17, 18, 0, 8,  7, 9,  6, 10, 5,
                                      11, 4,  12, 3, 13, 2, 14, 1, 15};
        for (auto symbol : order)
            writer.put(cl[symbol], 3);
        for (auto length : lengths)
            writer.put(meta[length]);
        for (auto length : distances)
            writer.put(meta[length]);
        writer.finish();
        header_bits = overhead - 1 - lengths[256];
        header = std::move(sink.data);
    }
};
const Book &book_for(unsigned width) {
    static const std::array<Book, 7> books{Book(9, false),  Book(10, false), Book(11, false),
                                           Book(12, false), Book(13, false), Book(14, false),
                                           Book(15, false)};
    return books.at(width - 9);
}
const Book &fat_book() {
    static const Book book(15, true);
    return book;
}
std::uint64_t encoded_size(std::uint64_t n, unsigned width, std::uint64_t blocks,
                           unsigned overhead) {
    // Compute ceil((n*width + blocks*overhead)/8) without overflowing a
    // temporary bit count when the final byte count remains representable.
    auto bytes = add64(mul64(n / 8, width), mul64(blocks / 8, overhead));
    auto remainder = (n % 8) * width + (blocks % 8) * overhead;
    return add64(bytes, (remainder + 7) / 8);
}
std::uint64_t mixed_size(std::uint64_t n, unsigned width, std::uint64_t blocks, std::uint64_t lower,
                         std::uint64_t fat = 0) {
    if (!lower && !fat)
        return encoded_size(n, width, blocks, book_for(width).overhead);
    auto low_bytes = lower ? mul64(n / blocks, lower) + std::min(n % blocks, lower) : 0;
    std::uint64_t bytes = 0, bits = 0;
    auto add_bits = [&](std::uint64_t count, unsigned size) {
        bytes = add64(bytes, mul64(count / 8, size));
        bits += (count % 8) * size;
    };
    add_bits(n - low_bytes, width);
    add_bits(blocks - lower - fat, book_for(width).overhead);
    add_bits(fat, fat_book().overhead);
    if (lower) {
        add_bits(low_bytes, width - 1);
        add_bits(lower, book_for(width - 1).overhead);
    }
    return add64(bytes, (bits + 7) / 8);
}
std::uint64_t bounded_count(long double wanted, std::uint64_t least, std::uint64_t most) {
    if (wanted <= static_cast<long double>(least))
        return least;
    if (wanted >= static_cast<long double>(most))
        return most;
    return static_cast<std::uint64_t>(std::round(wanted));
}
class Reader {
  public:
    Reader(Source &source, std::uint64_t size, const Control &control)
        : source_(source), size_(size), control_(control) {}
    const std::uint8_t *data() const {
        return buffer_.data() + at_;
    }
    std::size_t available() {
        if (at_ == used_) {
            control_.check();
            auto request = static_cast<std::size_t>(
                std::min<std::uint64_t>(buffer_.size(), size_ - sums_.bytes));
            if (!request)
                return 0;
            used_ = source_.read(buffer_.data(), request);
            at_ = 0;
            if (!used_ || used_ > request)
                throw Error("source_changed");
            sums_.update(buffer_.data(), used_);
            if (control_.progress)
                control_.progress(sums_.bytes, size_);
        }
        return used_ - at_;
    }
    void consume(std::size_t n) {
        at_ += n;
    }
    Checksums finish() {
        if (sums_.bytes != size_ || at_ != used_)
            throw Error("internal");
        std::uint8_t extra;
        if (source_.read(&extra, 1))
            throw Error("source_changed");
        control_.check();
        return sums_;
    }

  private:
    Source &source_;
    std::uint64_t size_;
    Control control_;
    Checksums sums_;
    std::array<std::uint8_t, StreamBufferSize> buffer_{};
    std::size_t at_ = 0, used_ = 0;
};
} // namespace
EncodingPlan plan_deflate(std::uint64_t n, double desired, std::uint64_t cap, bool maximize,
                          bool pure, bool wide) {
    auto maxk = n ? (cap ? std::min(n, cap) : n) : 1;
    if (pure)
        maxk = 1;
    if (maximize)
        return {15, maxk, mixed_size(n, 15, maxk, 0, wide ? maxk : 0), 0, wide ? maxk : 0};
    EncodingPlan best{};
    auto score = std::make_tuple(std::numeric_limits<long double>::infinity(), UINT64_MAX, 0);
    bool found = false;
    for (unsigned width = 9; width <= 15; ++width) {
        const auto &book = book_for(width);
        long double guess =
            (static_cast<long double>(desired) * 8 - static_cast<long double>(n) * width) /
            book.overhead;
        auto k = bounded_count(guess, 1, maxk);
        std::array<std::uint64_t, 5> choices{1, maxk, k, k > 1 ? k - 1 : 1,
                                             k < maxk ? k + 1 : maxk};
        for (auto count : choices) {
            std::uint64_t bytes;
            try {
                bytes = encoded_size(n, width, count, book.overhead);
            } catch (const Error &error) {
                if (error.key == "size_overflow")
                    continue;
                throw;
            }
            auto candidate = std::make_tuple(std::abs(static_cast<long double>(bytes) - desired),
                                             count, -static_cast<int>(width));
            if (!found || candidate < score) {
                found = true;
                score = candidate;
                best = {width, count, bytes};
            }
        }
    }
    // Mix adjacent valid Huffman books across real blocks. This fills the large
    // gaps between uniform-book plans without empty blocks or extra payload.
    if (!pure && n) {
        for (unsigned width = 10; width <= 15; ++width) {
            auto upper = bounded_count((static_cast<long double>(desired) * 8 -
                                        static_cast<long double>(n) * width) /
                                           book_for(width).overhead, 1, maxk);
            auto lower = bounded_count((static_cast<long double>(desired) * 8 -
                                        static_cast<long double>(n) * (width - 1)) /
                                           book_for(width - 1).overhead, 1, maxk);
            for (auto count : {upper, std::min(maxk, upper + (upper < maxk)), lower,
                               lower > 1 ? lower - 1 : 1}) {
                std::uint64_t a = 0, b = count;
                while (a < b) {
                    auto mid = a + (b - a) / 2;
                    if (static_cast<long double>(mixed_size(n, width, count, mid)) > desired)
                        a = mid + 1;
                    else
                        b = mid;
                }
                for (auto low : {a, a ? a - 1 : 0}) {
                    auto bytes = mixed_size(n, width, count, low);
                    auto candidate = std::make_tuple(
                        std::abs(static_cast<long double>(bytes) - desired), count,
                        -static_cast<int>(width));
                    if (candidate < score) {
                        score = candidate;
                        best = {width, count, bytes, low};
                    }
                }
            }
        }
    }
    // Past the lean books' reach, trade blocks (-1387 bits each) for fat headers
    // (+914 each) over a window of block counts, e.g. (-2, +3) is -32 bits, then
    // trim with width-14 leading blocks (about 5 bits each) to land close.
    if (wide && !pure && n && found) {
        try {
            if (desired > static_cast<long double>(mixed_size(n, 15, maxk, 0))) {
                auto step = fat_book().overhead - book_for(15).overhead;
                for (std::uint64_t t = 0; t <= 32 && t < maxk; ++t) {
                    auto k = maxk - t;
                    auto fat = bounded_count(
                        (static_cast<long double>(desired) - mixed_size(n, 15, k, 0)) * 8 / step, 0,
                        k);
                    for (auto f : {fat, std::min(k, fat + 1)}) {
                        std::uint64_t a = 0, b = k - f;
                        while (a < b) {
                            auto mid = a + (b - a) / 2;
                            if (static_cast<long double>(mixed_size(n, 15, k, mid, f)) > desired)
                                a = mid + 1;
                            else
                                b = mid;
                        }
                        for (auto low : {a, a ? a - 1 : 0}) {
                            auto bytes = mixed_size(n, 15, k, low, f);
                            auto candidate = std::make_tuple(
                                std::abs(static_cast<long double>(bytes) - desired), k, -15);
                            if (candidate < score) {
                                score = candidate;
                                best = {15, k, bytes, low, f};
                            }
                        }
                    }
                }
            }
        } catch (const Error &error) {
            if (error.key != "size_overflow")
                throw;
        }
    }
    if (!found)
        throw Error("size_overflow");
    return best;
}
namespace {
constexpr std::uint64_t StoredChunkMax = 65536;
// One literal after a full LZMA state reset is nine range-coded bits, each in a
// fresh probability-1/2 context, so the flushed range coder always takes 6 bytes
// whatever the byte value. With the 6-byte chunk header a coded byte costs 12.
constexpr std::uint64_t LzmaChunk = 12;
constexpr std::uint8_t LzmaProperties = (2 * 5 + 0) * 9 + 3; // pb=2, lp=0, lc=3
constexpr std::uint64_t XzBlockHeader = 12;
std::uint64_t vli_size(std::uint64_t n) {
    std::uint64_t size = 1;
    while (n >>= 7)
        ++size;
    return size;
}
Bytes vli(std::uint64_t n) {
    if (n > INT64_MAX)
        throw Error("size_overflow");
    Bytes out;
    do {
        auto c = static_cast<std::uint8_t>(n & 127);
        n >>= 7;
        out.push_back(c | (n ? 128 : 0));
    } while (n);
    return out;
}
// LZMA2 chunk layout: `fat_blocks` leading one-byte LZMA chunks, then the
// remaining bytes spread evenly over stored chunks of at most 64 KiB.
struct Chunks {
    std::uint64_t count, packed, q = 0, r = 0;
    Chunks(std::uint64_t n, const EncodingPlan &p) : count(p.blocks), packed(p.fat_blocks) {
        if (packed > count || packed > n)
            throw Error("internal");
        auto stored = count - packed, rest = n - packed;
        if (stored) {
            q = rest / stored;
            r = rest % stored;
        }
        if (stored ? !q || q + (r ? 1 : 0) > StoredChunkMax : rest != 0)
            throw Error("internal");
    }
    std::uint64_t input(std::uint64_t c) const {
        return c < packed ? 1 : q + (c - packed < r ? 1 : 0);
    }
};
std::uint64_t lzma2_size(std::uint64_t n, std::uint64_t count, std::uint64_t packed) {
    return add64(add64(mul64(LzmaChunk, packed), mul64(3, count - packed)), n - packed + 1);
}
// Most one-byte LZMA chunks `count` chunks can hold while the stored rest fits.
std::uint64_t packed_limit(std::uint64_t n, std::uint64_t count) {
    if (count == n)
        return n;
    auto spill = n - count;
    return count - (spill / (StoredChunkMax - 1) + (spill % (StoredChunkMax - 1) != 0));
}
void lzma_chunk(std::uint8_t byte, bool reset_dictionary, std::uint8_t (&out)[LzmaChunk]) {
    out[0] = reset_dictionary ? 0xe0 : 0xc0; // state reset and new properties
    out[1] = out[2] = out[3] = 0;            // unpacked size - 1
    out[4] = LzmaChunk - 7;                  // packed size - 1
    out[5] = LzmaProperties;
    std::uint64_t low = 0;
    std::uint32_t range = 0xffffffffu;
    std::uint8_t cache = 0;
    std::size_t pending = 1, at = 6;
    auto shift = [&] {
        if (low < 0xff000000u || low > 0xffffffffu) {
            auto carry = static_cast<std::uint8_t>(low >> 32);
            auto value = cache;
            do {
                if (at == LzmaChunk)
                    throw Error("internal");
                out[at++] = static_cast<std::uint8_t>(value + carry);
                value = 0xff;
            } while (--pending);
            cache = static_cast<std::uint8_t>(low >> 24);
        }
        ++pending;
        low = (low & 0x00ffffffu) << 8;
    };
    auto bit = [&](unsigned value) {
        auto bound = (range >> 11) * 1024;
        if (value) {
            low += bound;
            range -= bound;
        } else
            range = bound;
        while (range < (1u << 24)) {
            range <<= 8;
            shift();
        }
    };
    bit(0); // is_match = 0: a literal
    for (int i = 7; i >= 0; --i)
        bit((byte >> i) & 1);
    for (int i = 0; i < 5; ++i)
        shift();
    if (at != LzmaChunk)
        throw Error("internal");
}
class CountingSink final : public Sink {
  public:
    explicit CountingSink(Sink &sink) : sink_(sink) {}
    void write(const std::uint8_t *p, std::size_t n) override {
        sink_.write(p, n);
        written = add64(written, n);
    }
    std::uint64_t written = 0;

  private:
    Sink &sink_;
};
// Writes chunks [first, end) as one LZMA2 stream with its end marker.
template <class Seen>
void write_chunks(Reader &reader, const Chunks &chunks, std::uint64_t first, std::uint64_t end,
                  Sink &writer, const Control &control, Seen &&seen) {
    for (auto c = first; c < end; ++c) {
        control.check();
        auto count = chunks.input(c);
        if (c < chunks.packed) {
            if (!reader.available())
                throw Error("internal");
            std::uint8_t chunk[LzmaChunk];
            lzma_chunk(*reader.data(), c == first, chunk);
            seen(reader.data(), 1);
            reader.consume(1);
            writer.write(chunk, LzmaChunk);
            continue;
        }
        std::uint8_t header[] = {static_cast<std::uint8_t>(c == first ? 1 : 2),
                                 static_cast<std::uint8_t>((count - 1) >> 8),
                                 static_cast<std::uint8_t>(count - 1)};
        writer.write(header, 3);
        while (count) {
            auto amount =
                static_cast<std::size_t>(std::min<std::uint64_t>(count, reader.available()));
            if (!amount)
                throw Error("internal");
            seen(reader.data(), amount);
            writer.write(reader.data(), amount);
            reader.consume(amount);
            count -= amount;
        }
    }
    std::uint8_t end_marker = 0;
    writer.write(&end_marker, 1);
}
// xz Blocks 0..x-2 each hold one chunk; the last holds the rest. Leading LZMA
// chunks come first, then stored ones whose first r carry q+1 bytes, so the
// blocks fall into four runs of identical size.
struct XzRun {
    std::uint64_t count, input, data; // data includes the LZMA2 end marker
};
std::array<XzRun, 4> xz_runs(std::uint64_t n, const EncodingPlan &p) {
    Chunks chunks(n, p);
    if (!p.xz_blocks || p.xz_blocks > std::max<std::uint64_t>(1, chunks.count))
        throw Error("internal");
    auto singles = p.xz_blocks - 1;
    auto coded = std::min(singles, chunks.packed), stored = singles - coded;
    auto longer = std::min(stored, chunks.r), shorter = stored - longer;
    auto single_input = add64(coded, add64(mul64(longer, chunks.q + 1), mul64(shorter, chunks.q)));
    auto last_coded = chunks.packed - coded, last_input = n - single_input;
    auto last_stored = chunks.count - chunks.packed - stored;
    auto last_data = add64(add64(mul64(LzmaChunk, last_coded), mul64(3, last_stored)),
                           last_input - last_coded + 1);
    return {{{coded, 1, LzmaChunk + 1},
             {longer, chunks.q + 1, chunks.q + 5},
             {shorter, chunks.q, chunks.q + 4},
             {1, last_input, last_data}}};
}
std::uint64_t xz_check(const EncodingPlan &p) {
    return p.xz_blocks > 1 ? 32 : 4; // SHA-256 or CRC32
}
struct Sha256 {
    mbedtls_sha256_context ctx;
    Sha256() {
        mbedtls_sha256_init(&ctx);
        if (mbedtls_sha256_starts(&ctx, 0))
            throw Error("crypto");
    }
    ~Sha256() {
        mbedtls_sha256_free(&ctx);
    }
};
} // namespace
namespace {
// Standalone 1-byte XZ stream with a single LZMA2 filter (no stacked BCJ filters),
// explicit Compressed/Uncompressed Size fields (12 B Block Header), 1-byte LZMA-coded
// chunk + EOS (padded to 16 B), SHA-256 check (32 B), Index (8 B), Stream Header (12 B)
// and Footer (12 B) = 92 bytes/byte (9,200%), with no 16 GiB Index cap.
constexpr std::uint64_t XzFourFilterStream = 92;
std::uint64_t xz_single_stream_size(std::uint64_t n, const EncodingPlan &p) {
    auto check = xz_check(p);
    std::uint64_t blocks = 0, index = 1 + vli_size(p.xz_blocks);
    for (const auto &run : xz_runs(n, p)) {
        if (!run.count)
            continue;
        auto unpadded = add64(XzBlockHeader + check, run.data);
        blocks =
            add64(blocks, mul64(run.count, add64(XzBlockHeader + check, align64(run.data, 4))));
        index = add64(index, mul64(run.count, vli_size(unpadded) + vli_size(run.input)));
    }
    // Backward Size stores (Index size / 4 - 1) in 32 bits: at most 16 GiB.
    if (align64(index, 4) / 4 > 0xffffffffu)
        throw Error("size_overflow");
    // Stream header and footer are 12 bytes each; the Index ends with CRC32.
    return add64(add64(24, blocks), add64(align64(index, 4), 4));
}
} // namespace
std::uint64_t xz_size(std::uint64_t n, const EncodingPlan &p) {
    if (!p.extra_streams)
        return xz_single_stream_size(n, p);
    if (p.extra_streams > n || p.extra_streams > p.blocks || p.extra_streams > p.fat_blocks ||
        p.extra_streams > p.xz_blocks)
        throw Error("internal");
    auto leading = mul64(p.extra_streams, XzFourFilterStream);
    if (p.extra_streams == n) {
        if (p.blocks != n || p.fat_blocks != n || p.xz_blocks != n)
            throw Error("internal");
        return leading;
    }
    EncodingPlan tail = p;
    tail.blocks -= p.extra_streams;
    tail.fat_blocks -= p.extra_streams;
    tail.xz_blocks -= p.extra_streams;
    tail.extra_streams = 0;
    return add64(leading, xz_single_stream_size(n - p.extra_streams, tail));
}
EncodingPlan plan_lzma2(std::uint64_t n, double desired, std::uint64_t cap, bool maximize,
                        bool pure, bool wide) {
    if (!n)
        return {0, 0, 1};
    auto least = n / 65536 + (n % 65536 != 0), most = cap ? std::min(n, cap) : n;
    if (most < least)
        throw Error("block_limit");
    auto make = [&](std::uint64_t count, std::uint64_t packed) {
        return EncodingPlan{0, count, lzma2_size(n, count, packed), 0, packed};
    };
    if (pure)
        return make(least, 0);
    if (maximize)
        return make(most, wide ? packed_limit(n, most) : 0);
    auto count = bounded_count((static_cast<long double>(desired) - n - 1) / 3, least, most);
    auto best = make(count, 0);
    auto error = [&](const EncodingPlan &p) {
        return std::abs(static_cast<long double>(p.packed_size) - desired);
    };
    // Past the reach of stored chunks, LZMA-code leading bytes (+8 bytes each)
    // and drop up to seven chunks (-3 each) to land on the exact size.
    if (wide && count == most && desired > static_cast<long double>(best.packed_size)) {
        try {
            for (std::uint64_t t = 0; t < 8 && t <= most - least; ++t) {
                auto c = most - t, limit = packed_limit(n, c);
                auto want = bounded_count(
                    (static_cast<long double>(desired) - lzma2_size(n, c, 0)) / 8, 0, limit);
                for (auto z : {want, std::min(limit, want + 1)}) {
                    auto candidate = make(c, z);
                    if (error(candidate) < error(best))
                        best = candidate;
                }
            }
        } catch (const Error &e) {
            if (e.key != "size_overflow")
                throw;
        }
    }
    return best;
}
EncodingPlan plan_xz(std::uint64_t n, double desired, std::uint64_t cap, bool maximize, bool pure) {
    if (!n)
        return {0, 0, 1};
    auto least = n / 65536 + (n % 65536 != 0), most = cap ? std::min(n, cap) : n;
    if (most < least)
        throw Error("block_limit");
    // packed_bytes counts each Block's own LZMA2 end marker.
    auto make = [&](std::uint64_t count, std::uint64_t packed, std::uint64_t blocks,
                    std::uint64_t streams = 0) {
        return EncodingPlan{0, count,  add64(lzma2_size(n, count, packed), blocks - 1),
                            0, packed, blocks, streams};
    };
    auto fits = [&](const EncodingPlan &p) {
        try {
            xz_size(n, p);
            return true;
        } catch (const Error &e) {
            if (e.key != "size_overflow")
                throw;
            return false;
        }
    };
    // The Index must stay within 16 GiB (32-bit Backward Size), which caps the
    // Block count near 8.6e9; the Index only grows with more Blocks.
    auto blocks_limit = [&](std::uint64_t count, std::uint64_t packed) {
        std::uint64_t lo = 1, hi = count;
        while (lo < hi) {
            auto mid = lo + (hi - lo + 1) / 2;
            if (fits(make(count, packed, mid)))
                lo = mid;
            else
                hi = mid - 1;
        }
        return lo;
    };
    if (pure)
        return make(least, 0, 1);
    if (maximize) {
        auto packed = packed_limit(n, most);
        if (packed == n)
            return make(n, n, n, n);
        // Leading `packed` one-byte LZMA chunks become standalone 112-B 4-filter streams;
        // remaining stored chunks go into one trailing stream within the Index limit.
        auto tail_chunks = most - packed;
        std::uint64_t lo = 1, hi = tail_chunks;
        while (lo < hi) {
            auto mid = lo + (hi - lo + 1) / 2;
            if (fits(make(most, packed, packed + mid, packed)))
                lo = mid;
            else
                hi = mid - 1;
        }
        return make(most, packed, packed + lo, packed);
    }
    long double wanted = desired;
    // Stored chunks in one CRC32 Block: replay 0.1.1's fixed point, whose first
    // pass saw an empty stream, so in-reach targets keep its exact layout.
    auto overhead = add64(44, align64(3 + vli_size(n), 4));
    EncodingPlan best{};
    long double error = 0;
    std::uint64_t last = UINT64_MAX;
    for (int pass = 0; pass < 8; ++pass) {
        auto available = desired - static_cast<double>(overhead);
        auto p = make(bounded_count((static_cast<long double>(available) - n - 1) / 3, least, most),
                      0, 1);
        auto size = xz_size(n, p);
        auto e = std::abs(static_cast<long double>(size) - wanted);
        if (!pass || e < error) {
            best = p;
            error = e;
        }
        if (size == last || e == 0)
            break;
        last = size;
        overhead = size - p.packed_size;
    }
    auto consider = [&](const EncodingPlan &p) {
        if (!fits(p))
            return;
        auto e = std::abs(static_cast<long double>(xz_size(n, p)) - wanted);
        if (e < error) {
            error = e;
            best = p;
        }
    };
    try {
        // Then LZMA-coded leading bytes, then one Block per chunk with SHA-256
        // checks, each only past the reach of the previous step. Size grows
        // monotonically with the LZMA-coded count and with the Block count.
        auto closest_packed = [&](std::uint64_t c, std::uint64_t x) {
            std::uint64_t a = 0, b = packed_limit(n, c);
            while (a < b) {
                auto mid = a + (b - a) / 2;
                if (!fits(make(c, mid, x)) || xz_size(n, make(c, mid, x)) >= wanted)
                    b = mid;
                else
                    a = mid + 1;
            }
            consider(make(c, a, x));
            if (a)
                consider(make(c, a - 1, x));
        };
        if (wanted > xz_size(n, make(most, 0, 1)))
            for (std::uint64_t t = 0; t < 8 && t <= most - least; ++t)
                closest_packed(most - t, 1);
        auto full = packed_limit(n, most);
        auto top = blocks_limit(most, full);
        if (wanted > xz_size(n, make(most, full, 1))) {
            std::uint64_t lo = 1, hi = top;
            while (lo < hi) {
                auto mid = lo + (hi - lo + 1) / 2;
                if (xz_size(n, make(most, full, mid)) <= wanted)
                    lo = mid;
                else
                    hi = mid - 1;
            }
            for (auto x = lo; x <= std::min(top, lo + 3); ++x)
                for (std::uint64_t t = 0; t < 8 && t <= most - least && most - t >= x; ++t)
                    closest_packed(most - t, x);
        }
        // Beyond single-stream SHA-256 reach (62 B/B), escalate to standalone 112-B
        // 4-filter (3x BCJ + LZMA2) concatenated streams (up to 11,200%, no Index cap).
        if (full && wanted > xz_size(n, make(most, full, top))) {
            auto make_multi = [&](std::uint64_t s) {
                if (s == n)
                    return make(n, n, n, n);
                auto rem_blocks = std::min(most - s, top > s ? top - s : std::uint64_t(1));
                auto p = make(most, full, s + rem_blocks, s);
                if (!fits(p))
                    p = make(most, full, s + 1, s);
                return p;
            };
            std::uint64_t lo = 1, hi = full;
            while (lo < hi) {
                auto mid = lo + (hi - lo + 1) / 2;
                auto cand = make_multi(mid);
                if (fits(cand) && xz_size(n, cand) <= wanted)
                    lo = mid;
                else
                    hi = mid - 1;
            }
            for (std::uint64_t d = 0; d <= 2; ++d) {
                if (lo + d <= full)
                    consider(make_multi(lo + d));
                if (d && lo > d)
                    consider(make_multi(lo - d));
            }
        }
    } catch (const Error &e) {
        if (e.key != "size_overflow")
            throw;
    }
    return best;
}
Checksums stream_deflate(Source &source, std::uint64_t n, const EncodingPlan &plan, Sink &output,
                         const Control &control) {
    if (plan.width < 9 || plan.width > 15 || !plan.blocks ||
        plan.blocks > std::max<std::uint64_t>(1, n))
        throw Error("internal");
    if (plan.lower_blocks > plan.blocks || (plan.lower_blocks && plan.width == 9) ||
        plan.fat_blocks > plan.blocks - plan.lower_blocks || (plan.fat_blocks && plan.width != 15))
        throw Error("internal");
    BitWriter writer(output);
    Reader reader(source, n, control);
    auto q = n / plan.blocks, r = n % plan.blocks;
    auto fat_from = plan.blocks - plan.fat_blocks;
    for (std::uint64_t block = 0; block < plan.blocks; ++block) {
        control.check();
        const auto &book = block >= fat_from
                               ? fat_book()
                               : book_for(plan.width - (block < plan.lower_blocks ? 1 : 0));
        writer.put(block + 1 == plan.blocks, 1);
        writer.bitstring(book.header, book.header_bits);
        auto left = q + (block < r ? 1 : 0);
        while (left) {
            auto amount =
                static_cast<std::size_t>(std::min<std::uint64_t>(left, reader.available()));
            if (!amount)
                throw Error("internal");
            const auto *data = reader.data();
            for (std::size_t i = 0; i < amount; ++i)
                writer.put(book.literals[data[i]]);
            reader.consume(amount);
            left -= amount;
        }
        writer.put(book.literals[256]);
    }
    auto sums = reader.finish();
    if (writer.finish() != plan.packed_size)
        throw Error("internal");
    return sums;
}
Checksums stream_lzma2(Source &source, std::uint64_t n, const EncodingPlan &plan, Sink &output,
                       const Control &control) {
    Chunks chunks(n, plan);
    Reader reader(source, n, control);
    BufferedSink writer(output);
    CountingSink counted(writer);
    write_chunks(reader, chunks, 0, chunks.count, counted, control,
                 [](const std::uint8_t *, std::size_t) {});
    writer.finish();
    if (counted.written != plan.packed_size)
        throw Error("internal");
    return reader.finish();
}
namespace {
void write_xz_four_filter_stream(std::uint8_t byte_val, Sink &out) {
    // Prebuilt constant header (12 B stream header + 32 B 4-filter block header) and
    // constant suffix (8 B index + 12 B stream footer) for a 1-byte SHA-256 XZ stream.
    struct Template {
        Bytes prefix, suffix;
        Template() {
            Bytes flags{0, 0x0a};
            prefix = {0xfd, '7', 'z', 'X', 'Z', 0, 0, 0x0a};
            le(prefix, crc32(flags), 4);
            // 12-byte Block Header: Flags=0xC0 (1 LZMA2 filter + CompSize=13 + UncompSize=1),
            // LZMA2 (0x21, dict=8), 1 zero alignment byte, CRC32.
            Bytes bh{2, 0xc0, 13, 1, 0x21, 1, 8, 0};
            le(bh, crc32(bh), 4);
            append(prefix, bh);
            // Index (8 B): indicator=0, records=1, unpadded=12+13+32=57, uncompressed=1, CRC32.
            Bytes idx{0, 1, 57, 1};
            suffix = idx;
            le(suffix, crc32(idx), 4);
            // Footer (12 B): CRC32(bwd_size=1 + flags) + bwd_size=1 + flags + "YZ".
            Bytes footer;
            le(footer, 1, 4);
            append(footer, flags);
            le(suffix, crc32(footer), 4);
            append(suffix, footer);
            append(suffix, std::string("YZ"));
        }
    };
    static const Template tmpl;
    out.bytes(tmpl.prefix);
    std::uint8_t data[16]{};
    std::uint8_t chunk[LzmaChunk];
    lzma_chunk(byte_val, true, chunk);
    std::memcpy(data, chunk, LzmaChunk);
    data[LzmaChunk] = 0; // LZMA2 EOS, followed by 3 zero alignment bytes
    out.write(data, sizeof data);
    Sha256 sha;
    if (mbedtls_sha256_update(&sha.ctx, &byte_val, 1))
        throw Error("crypto");
    std::uint8_t digest[32];
    if (mbedtls_sha256_finish(&sha.ctx, digest))
        throw Error("crypto");
    out.write(digest, sizeof digest);
    out.bytes(tmpl.suffix);
}
void write_xz_single_stream(Reader &reader, std::uint64_t n, const EncodingPlan &plan,
                            CountingSink &counted, const Control &control) {
    Chunks chunks(n, plan);
    auto check = xz_check(plan);
    auto runs = xz_runs(n, plan);
    Bytes flags{0, static_cast<std::uint8_t>(check == 32 ? 0x0a : 0x01)};
    Bytes header{0xfd, '7', 'z', 'X', 'Z', 0};
    append(header, flags);
    le(header, crc32(flags), 4);
    counted.bytes(header);
    // Every Block: one LZMA2 filter, 64 KiB dictionary, no optional size fields.
    Bytes block{2, 0, 0x21, 1, 8, 0, 0, 0};
    le(block, crc32(block), 4);
    for (std::uint64_t j = 0; j < plan.xz_blocks; ++j) {
        auto start = counted.written;
        counted.bytes(block);
        Checksums sums;
        Sha256 sha;
        write_chunks(reader, chunks, j, j + 1 == plan.xz_blocks ? chunks.count : j + 1, counted,
                     control, [&](const std::uint8_t *p, std::size_t k) {
                         if (check == 32) {
                             if (mbedtls_sha256_update(&sha.ctx, p, k))
                                 throw Error("crypto");
                         } else
                             sums.update(p, k);
                     });
        counted.bytes(Bytes(static_cast<std::size_t>((4 - (counted.written - start) % 4) % 4), 0));
        Bytes digest(check);
        if (check == 32) {
            if (mbedtls_sha256_finish(&sha.ctx, digest.data()))
                throw Error("crypto");
        } else {
            digest.clear();
            le(digest, sums.crc32(), 4);
        }
        counted.bytes(digest);
    }
    // The Index lists every Block in order; streamed, since there may be billions.
    Checksums index_sums;
    std::uint64_t index_size = 0;
    auto put = [&](const Bytes &value) {
        index_sums.update(value.data(), value.size());
        counted.bytes(value);
        index_size += value.size();
    };
    put({0});
    put(vli(plan.xz_blocks));
    for (const auto &run : runs) {
        if (!run.count)
            continue;
        auto record = vli(add64(XzBlockHeader + check, run.data));
        append(record, vli(run.input));
        for (std::uint64_t k = 0; k < run.count; ++k) {
            if (!(k & 0xffff))
                control.check();
            put(record);
        }
    }
    put(Bytes(static_cast<std::size_t>((4 - index_size % 4) % 4), 0));
    Bytes tail;
    le(tail, index_sums.crc32(), 4);
    Bytes footer;
    le(footer, index_size / 4, 4);
    append(footer, flags);
    le(tail, crc32(footer), 4);
    append(tail, footer);
    append(tail, std::string("YZ"));
    counted.bytes(tail);
}
} // namespace
Checksums stream_xz(Source &source, std::uint64_t n, const EncodingPlan &plan, Sink &output,
                    const Control &control) {
    auto total = xz_size(n, plan);
    BufferedSink writer(output);
    CountingSink counted(writer);
    Reader reader(source, n, control);
    for (std::uint64_t s = 0; s < plan.extra_streams; ++s) {
        control.check();
        if (!reader.available())
            throw Error("internal");
        auto b = *reader.data();
        reader.consume(1);
        write_xz_four_filter_stream(b, counted);
    }
    if (plan.extra_streams < n || !n) {
        EncodingPlan tail = plan;
        tail.blocks -= plan.extra_streams;
        tail.fat_blocks -= plan.extra_streams;
        tail.xz_blocks -= plan.extra_streams;
        tail.extra_streams = 0;
        write_xz_single_stream(reader, n - plan.extra_streams, tail, counted, control);
    }
    writer.finish();
    if (counted.written != total)
        throw Error("internal");
    return reader.finish();
}
Bytes encode_deflate(const Bytes &input, const EncodingPlan &plan, const Control &control) {
    MemorySource source(input);
    VectorSink sink;
    stream_deflate(source, input.size(), plan, sink, control);
    return std::move(sink.data);
}
Bytes encode_lzma2(const Bytes &input, const EncodingPlan &plan, const Control &control) {
    MemorySource source(input);
    VectorSink sink;
    stream_lzma2(source, input.size(), plan, sink, control);
    return std::move(sink.data);
}
Bytes encode_xz(const Bytes &input, const EncodingPlan &plan, const Control &control) {
    MemorySource source(input);
    VectorSink sink;
    stream_xz(source, input.size(), plan, sink, control);
    return std::move(sink.data);
}

// ======================== Multi-Member GZIP (RFC 1952) ========================
namespace {
// One standalone 1-byte GZIP member: 10-byte standard header + 290-byte fat DEFLATE
// (2316 bits rounded up to byte boundary) + 8-byte CRC32 & ISIZE trailer = 308 bytes.
constexpr std::uint64_t GzipFatMemberBytes = 308;
constexpr std::uint64_t GzipFatDeflateBytes = 290;
} // namespace
std::uint64_t gzip_size(std::uint64_t n, const EncodingPlan &plan) {
    if (!plan.extra_streams)
        return add64(plan.packed_size, 18);
    if (plan.extra_streams > n || plan.extra_streams > plan.blocks)
        throw Error("internal");
    auto leading = mul64(plan.extra_streams, GzipFatMemberBytes);
    if (plan.extra_streams == n)
        return leading;
    auto rem = n - plan.extra_streams;
    auto rem_blocks = plan.blocks - plan.extra_streams;
    auto rem_packed = mixed_size(rem, plan.width, rem_blocks, plan.lower_blocks, plan.fat_blocks);
    return add64(leading, add64(18, rem_packed));
}
EncodingPlan plan_gzip(std::uint64_t n, double desired, std::uint64_t cap, bool maximize,
                       bool pure, bool wide) {
    auto maxk = n ? (cap ? std::min(n, cap) : n) : 1;
    if (pure || !n || !wide) {
        auto p = plan_deflate(n, desired - 18.0, cap, maximize, pure, wide);
        return p;
    }
    if (maximize) {
        if (maxk == n)
            return {15, n, mul64(n, GzipFatDeflateBytes), 0, n, 1, n};
        // Cap < n: leading (maxk - 1) bytes as 308-B members, rest in 1 trailing fat block.
        if (maxk == 1)
            return plan_deflate(n, 0, 1, true, false, true);
        auto m = maxk - 1;
        auto rem_packed = mixed_size(n - m, 15, 1, 0, 1);
        return {15, maxk, add64(mul64(m, GzipFatDeflateBytes), rem_packed), 0, 1, 1, m};
    }
    auto single = plan_deflate(n, desired - 18.0, cap, false, false, true);
    auto single_max = plan_deflate(n, 0, cap, true, false, true);
    if (desired <= static_cast<double>(add64(single_max.packed_size, 18)) || maxk < 2)
        return single;
    // Escalate to RFC 1952 concatenated members (each extra 1-byte member adds ~18.5 B).
    auto best = single;
    auto best_err = std::abs(static_cast<long double>(gzip_size(n, best)) - desired);
    auto max_m = (maxk == n) ? n : (maxk - 1);
    auto make_m = [&](std::uint64_t m) -> EncodingPlan {
        if (m == n)
            return {15, n, mul64(n, GzipFatDeflateBytes), 0, n, 1, n};
        auto rem = n - m;
        auto rem_cap = maxk - m;
        auto rem_target = desired - static_cast<double>(mul64(m, GzipFatMemberBytes)) - 18.0;
        auto tp = plan_deflate(rem, rem_target, rem_cap, false, false, true);
        return {tp.width, m + tp.blocks, add64(mul64(m, GzipFatDeflateBytes), tp.packed_size),
                tp.lower_blocks, tp.fat_blocks, 1, m};
    };
    auto approx_m = bounded_count(
        (static_cast<long double>(desired) - static_cast<long double>(add64(single_max.packed_size, 18))) / 18.5L,
        1, max_m);
    for (std::uint64_t d = 0; d <= 4; ++d) {
        for (auto m : {approx_m + d <= max_m ? approx_m + d : max_m,
                       approx_m > d ? approx_m - d : std::uint64_t(1)}) {
            try {
                auto cand = make_m(m);
                auto err = std::abs(static_cast<long double>(gzip_size(n, cand)) - desired);
                if (err < best_err) {
                    best_err = err;
                    best = cand;
                }
            } catch (const Error &e) {
                if (e.key != "size_overflow")
                    throw;
            }
        }
    }
    return best;
}
Checksums stream_gzip(Source &source, std::uint64_t n, const EncodingPlan &plan, Sink &output,
                      const Control &control) {
    static const Bytes GzipHeader{31, 139, 8, 0, 0, 0, 0, 0, 0, 255};
    if (!plan.extra_streams) {
        output.bytes(GzipHeader);
        auto sums = stream_deflate(source, n, plan, output, control);
        Bytes tail;
        le(tail, sums.crc32(), 4);
        le(tail, n & 0xffffffffu, 4);
        output.bytes(tail);
        return sums;
    }
    auto total = gzip_size(n, plan);
    BufferedSink buffered(output);
    CountingSink counted(buffered);
    Reader reader(source, n, control);
    const auto &fat = fat_book();
    for (std::uint64_t m = 0; m < plan.extra_streams; ++m) {
        control.check();
        if (!reader.available())
            throw Error("internal");
        auto b = *reader.data();
        reader.consume(1);
        counted.bytes(GzipHeader);
        BitWriter bw(counted);
        bw.put(1, 1); // BFINAL = 1
        bw.bitstring(fat.header, fat.header_bits);
        bw.put(fat.literals[b]);
        bw.put(fat.literals[256]);
        if (bw.finish() != GzipFatDeflateBytes)
            throw Error("internal");
        Checksums one;
        one.update(&b, 1);
        Bytes tail;
        le(tail, one.crc32(), 4);
        le(tail, 1, 4);
        counted.bytes(tail);
    }
    if (plan.extra_streams < n) {
        auto rem = n - plan.extra_streams;
        auto rem_blocks = plan.blocks - plan.extra_streams;
        counted.bytes(GzipHeader);
        Checksums rem_sums;
        BitWriter bw(counted);
        auto q = rem / rem_blocks, r = rem % rem_blocks;
        auto fat_from = rem_blocks - plan.fat_blocks;
        for (std::uint64_t block = 0; block < rem_blocks; ++block) {
            control.check();
            const auto &book = block >= fat_from
                                   ? fat_book()
                                   : book_for(plan.width - (block < plan.lower_blocks ? 1 : 0));
            bw.put(block + 1 == rem_blocks, 1);
            bw.bitstring(book.header, book.header_bits);
            auto left = q + (block < r ? 1 : 0);
            while (left) {
                auto amount =
                    static_cast<std::size_t>(std::min<std::uint64_t>(left, reader.available()));
                if (!amount)
                    throw Error("internal");
                const auto *data = reader.data();
                rem_sums.update(data, amount);
                for (std::size_t i = 0; i < amount; ++i)
                    bw.put(book.literals[data[i]]);
                reader.consume(amount);
                left -= amount;
            }
            bw.put(book.literals[256]);
        }
        bw.finish();
        Bytes tail;
        le(tail, rem_sums.crc32(), 4);
        le(tail, rem & 0xffffffffu, 4);
        counted.bytes(tail);
    }
    buffered.finish();
    if (counted.written != total)
        throw Error("internal");
    return reader.finish();
}
Bytes encode_gzip(const Bytes &input, const EncodingPlan &plan, const Control &control) {
    MemorySource source(input);
    VectorSink sink;
    stream_gzip(source, input.size(), plan, sink, control);
    return std::move(sink.data);
}

// ======================== BZIP2 Anti-Compression Engine ========================
namespace {
class BitWriterMSB {
  public:
    explicit BitWriterMSB(Sink &output) : output_(output) {}
    void put(std::uint32_t value, unsigned bits) {
        for (int i = static_cast<int>(bits) - 1; i >= 0; --i) {
            cur_ = static_cast<std::uint8_t>((cur_ << 1) | ((value >> i) & 1u));
            if (++nbits_ == 8) {
                emit(cur_);
                cur_ = 0;
                nbits_ = 0;
            }
        }
    }
    void bitstring(const Bytes &bytes, std::uint64_t bits) {
        std::size_t at = 0;
        if (!nbits_) {
            while (bits >= 8) {
                emit(bytes[at++]);
                bits -= 8;
            }
        } else {
            while (bits >= 8) {
                std::uint8_t b = bytes[at++];
                emit(static_cast<std::uint8_t>((cur_ << (8 - nbits_)) | (b >> nbits_)));
                cur_ = static_cast<std::uint8_t>(b & ((1u << nbits_) - 1u));
                bits -= 8;
            }
        }
        if (bits)
            put(bytes[at] >> (8 - bits), static_cast<unsigned>(bits));
    }
    std::uint64_t finish() {
        if (nbits_) {
            emit(static_cast<std::uint8_t>(cur_ << (8 - nbits_)));
            cur_ = 0;
            nbits_ = 0;
        }
        flush();
        return bytes_;
    }

  private:
    void emit(std::uint8_t byte) {
        buf_[used_++] = byte;
        if (used_ == buf_.size())
            flush();
    }
    void flush() {
        if (used_) {
            output_.write(buf_.data(), used_);
            bytes_ = add64(bytes_, used_);
            used_ = 0;
        }
    }
    Sink &output_;
    std::array<std::uint8_t, StreamBufferSize> buf_{};
    std::size_t used_ = 0;
    std::uint8_t cur_ = 0;
    unsigned nbits_ = 0;
    std::uint64_t bytes_ = 0;
};
std::uint32_t bz2_crc32_byte(std::uint8_t b) {
    static const std::array<std::uint32_t, 256> table = [] {
        std::array<std::uint32_t, 256> t{};
        for (unsigned i = 0; i < 256; ++i) {
            std::uint32_t crc = 0xffffffffu ^ (i << 24);
            for (int k = 0; k < 8; ++k)
                crc = (crc & 0x80000000u) ? ((crc << 1) ^ 0x04c11db7u) : (crc << 1);
            t[i] = crc ^ 0xffffffffu;
        }
        return t;
    }();
    return table[b];
}
std::vector<Code> bz2_codes(const std::array<unsigned, 258> &lengths) {
    std::uint64_t sum = 0;
    for (auto l : lengths) {
        if (l < 1 || l > 20)
            throw Error("internal");
        sum += 1ull << (20 - l);
    }
    if (sum != (1ull << 20))
        throw Error("internal");
    std::vector<Code> result(258);
    unsigned code = 0;
    for (unsigned width = 1; width <= 20; ++width) {
        for (unsigned sym = 0; sym < 258; ++sym) {
            if (lengths[sym] == width) {
                result[sym] = {code, width};
                ++code;
            }
        }
        code <<= 1;
    }
    return result;
}
struct Bz2Template {
    unsigned num_groups = 2;
    std::uint64_t tables_bits = 0;
    std::uint64_t block_bits = 0; // total bits for 1-byte block (identical for all 256 bytes)
    Bytes tables_data;            // pre-encoded delta-length tables
    std::array<std::vector<Code>, 6> huffs;
    std::array<unsigned, 256> sel_for_byte{};

    explicit Bz2Template(bool fat) {
        std::vector<std::array<unsigned, 258>> lens;
        if (!fat) {
            // Lean 1-byte BZIP2 block: 2 uniform complete tables (256 data syms = 10 bits,
            // RUNB = 1 bit, EOB = 2 bits -> Kraft sum = 256/1024 + 1/2 + 1/4 = 1).
            num_groups = 2;
            std::array<unsigned, 258> flat{};
            flat.fill(10);
            flat[1] = 1;
            flat[257] = 2;
            lens = {flat, flat};
            sel_for_byte.fill(0);
        } else {
            // Fat 1-byte BZIP2 block: ALL 6 Huffman tables actively partition the 256 bytes
            // (42-43 distinct bytes per table, zero unused tables!). Each table g in 0..5 sets
            // its assigned bytes to length 20 and EOB (sym 257) to (20 - g), balancing the
            // (g + 1)-bit unary selector so every byte 0..255 takes exactly 41 bits.
            // Total block size = 41,408 bits = 5,176.000 B/B (519,000% multi-stream).
            num_groups = 6;
            std::vector<unsigned> bot(129, 7);
            bot[0] = bot[1] = 6;
            bot[125] = 8;
            bot[126] = 9;
            bot[127] = 10;
            bot[128] = 11;
            std::uint64_t bot_mass = 0;
            for (auto l : bot)
                bot_mass += 1ull << (20 - l);
            std::uint64_t rem_mass = (1ull << 20) - bot_mass;

            std::vector<unsigned> odd_syms, even_syms;
            for (unsigned s = 3; s <= 255; s += 2)
                odd_syms.push_back(s);
            even_syms.push_back(0);
            for (unsigned s = 2; s <= 256; s += 2)
                even_syms.push_back(s);
            std::array<std::vector<unsigned>, 6> buckets;
            buckets[0].assign(odd_syms.begin(), odd_syms.begin() + 43);
            buckets[1].assign(even_syms.begin(), even_syms.begin() + 43);
            buckets[2].assign(odd_syms.begin() + 43, odd_syms.begin() + 85);
            buckets[3].assign(even_syms.begin() + 43, even_syms.begin() + 86);
            buckets[4].assign(odd_syms.begin() + 85, odd_syms.end());
            buckets[5].assign(even_syms.begin() + 86, even_syms.end());

            lens.resize(6);
            for (unsigned g = 0; g < 6; ++g) {
                unsigned eob_len = 20 - g;
                std::uint64_t need_extra = rem_mass - (1ull << (20 - eob_len)) - 128;
                std::vector<unsigned> non20;
                for (unsigned l = 1; l < 20; ++l) {
                    std::uint64_t gain = (1ull << (20 - l)) - 1;
                    while (need_extra >= gain) {
                        non20.push_back(l);
                        need_extra -= gain;
                    }
                }
                if (need_extra != 0)
                    throw Error("internal");
                std::array<unsigned, 258> seq{};
                seq.fill(0);
                seq[257] = eob_len;
                std::vector<unsigned> high_pos;
                if (g % 2 == 0) {
                    for (unsigned p = 1; p <= 255; p += 2)
                        high_pos.push_back(p);
                } else {
                    bool has256 = std::find(buckets[g].begin(), buckets[g].end(), 256u) != buckets[g].end();
                    for (unsigned p = 0; p <= 254; p += 2)
                        if (!(has256 && p == 0))
                            high_pos.push_back(p);
                    if (has256)
                        high_pos.push_back(256);
                }
                std::size_t ni = 0;
                for (auto p : high_pos) {
                    bool in_bucket = std::find(buckets[g].begin(), buckets[g].end(), p) != buckets[g].end();
                    if (!in_bucket && ni < non20.size())
                        seq[p] = non20[ni++];
                    else
                        seq[p] = 20;
                }
                if (ni != non20.size())
                    throw Error("internal");
                std::size_t li = 0;
                for (unsigned p = 0; p < 258; ++p)
                    if (!seq[p])
                        seq[p] = bot[li++];
                if (li != 129)
                    throw Error("internal");
                lens[g] = seq;
                for (auto s : buckets[g]) {
                    unsigned b = s == 0 ? 0u : s - 1u;
                    sel_for_byte[b] = g;
                }
            }
        }
        for (unsigned g = 0; g < num_groups; ++g)
            huffs[g] = bz2_codes(lens[g]);
        VectorSink sink;
        BitWriterMSB bw(sink);
        std::uint64_t bits = 0;
        for (unsigned g = 0; g < num_groups; ++g) {
            unsigned curr = fat ? 20u : 10u;
            bw.put(curr, 5);
            bits += 5;
            for (unsigned sym = 0; sym < 258; ++sym) {
                unsigned target = lens[g][sym];
                while (curr < target) {
                    bw.put(2, 2);
                    ++curr;
                    bits += 2;
                }
                while (curr > target) {
                    bw.put(3, 2);
                    --curr;
                    bits += 2;
                }
                bw.put(0, 1);
                ++bits;
            }
        }
        bw.finish();
        tables_bits = bits;
        tables_data = std::move(sink.data);
        // Fixed per-block overhead: 48(magic)+32(crc)+1(rand)+24(origPtr)+272(inUse)+3(nGroups)+15(nSel) = 395 bits.
        unsigned payload_bits = fat ? 41u : 13u; // fat: (g+1)+20+(20-g) == 41; lean: 1+10+2 == 13
        block_bits = 395 + tables_bits + payload_bits;
    }
};
const Bz2Template &bz2_lean() {
    static const Bz2Template t(false);
    return t;
}
const Bz2Template &bz2_fat() {
    static const Bz2Template t(true);
    return t;
}
std::uint64_t bz2_single_stream_bytes(std::uint64_t n, std::uint64_t fat) {
    // 32 ("BZh9") + fat * fat_bits + (n - fat) * lean_bits + 80 (EOS + stream CRC)
    auto fat_bits = bz2_fat().block_bits;
    auto lean_bits = bz2_lean().block_bits;
    auto lean = n - fat;
    auto bytes = add64(mul64(fat / 8, fat_bits), mul64(lean / 8, lean_bits));
    auto rem = 112 + (fat % 8) * fat_bits + (lean % 8) * lean_bits;
    return add64(bytes, (rem + 7) / 8);
}
std::uint64_t bz2_one_byte_stream_bytes() {
    return (112 + bz2_fat().block_bits + 7) / 8; // 5,192 bytes/byte (519,200%)
}
void write_bz2_block(BitWriterMSB &bw, std::uint8_t b, std::uint32_t &stream_crc, bool fat) {
    const auto &tmpl = fat ? bz2_fat() : bz2_lean();
    bw.put(0x314159u, 24);
    bw.put(0x265359u, 24);
    auto bcrc = bz2_crc32_byte(b);
    bw.put(bcrc, 32);
    stream_crc = ((stream_crc << 1) | (stream_crc >> 31)) ^ bcrc;
    bw.put(0, 1);  // randomized = 0
    bw.put(0, 24); // origPtr = 0
    bw.put(0xffffu, 16);
    for (int i = 0; i < 16; ++i)
        bw.put(0xffffu, 16);
    bw.put(tmpl.num_groups, 3);
    bw.put(1, 15); // numSelectors = 1
    unsigned sel = tmpl.sel_for_byte[b];
    for (unsigned k = 0; k < sel; ++k)
        bw.put(1, 1);
    bw.put(0, 1);
    bw.bitstring(tmpl.tables_data, tmpl.tables_bits);
    unsigned sym = b == 0 ? 0u : static_cast<unsigned>(b) + 1u;
    auto code = tmpl.huffs[sel][sym];
    bw.put(code.value, code.size);
    auto eob = tmpl.huffs[sel][257];
    bw.put(eob.value, eob.size);
}
} // namespace
std::uint64_t bzip2_size(std::uint64_t n, const EncodingPlan &plan) {
    if (!n)
        return 14; // "BZh9" + 48-bit EOS + 32-bit CRC(0)
    if (plan.fat_blocks > n || plan.extra_streams > n || plan.extra_streams > plan.fat_blocks)
        throw Error("internal");
    if (!plan.extra_streams)
        return bz2_single_stream_bytes(n, plan.fat_blocks);
    auto leading = mul64(plan.extra_streams, bz2_one_byte_stream_bytes());
    if (plan.extra_streams == n)
        return leading;
    return add64(leading, bz2_single_stream_bytes(n - plan.extra_streams,
                                                  plan.fat_blocks - plan.extra_streams));
}
EncodingPlan plan_bzip2(std::uint64_t n, double desired, std::uint64_t cap, bool maximize,
                        bool pure, bool allow_multi_stream) {
    if (!n)
        return {0, 0, 14, 0, 0, 1, 0};
    if (cap && cap < n)
        throw Error("block_limit");
    auto make = [&](std::uint64_t fat, std::uint64_t streams) {
        EncodingPlan p{20, n, 0, 0, fat, 1, streams};
        p.packed_size = bzip2_size(n, p);
        return p;
    };
    if (pure)
        return make(0, 0);
    if (maximize)
        return make(n, allow_multi_stream ? n : 0);
    auto single_max = make(n, 0);
    if (!allow_multi_stream || desired <= static_cast<double>(single_max.packed_size)) {
        std::uint64_t lo = 0, hi = n;
        while (lo < hi) {
            auto mid = lo + (hi - lo) / 2;
            if (static_cast<long double>(bz2_single_stream_bytes(n, mid)) < desired)
                lo = mid + 1;
            else
                hi = mid;
        }
        auto best = make(lo, 0);
        if (lo) {
            auto alt = make(lo - 1, 0);
            if (std::abs(static_cast<long double>(alt.packed_size) - desired) <
                std::abs(static_cast<long double>(best.packed_size) - desired))
                best = alt;
        }
        return best;
    }
    // Past single-stream BZIP2 reach (~517,788%), concatenate 1-byte streams (~519,200%).
    std::uint64_t lo = 0, hi = n;
    while (lo < hi) {
        auto mid = lo + (hi - lo) / 2;
        if (static_cast<long double>(make(n, mid).packed_size) < desired)
            lo = mid + 1;
        else
            hi = mid;
    }
    auto best = make(n, lo);
    if (lo) {
        auto alt = make(n, lo - 1);
        if (std::abs(static_cast<long double>(alt.packed_size) - desired) <
            std::abs(static_cast<long double>(best.packed_size) - desired))
            best = alt;
    }
    return best;
}
Checksums stream_bzip2(Source &source, std::uint64_t n, const EncodingPlan &plan, Sink &output,
                       const Control &control) {
    auto total = bzip2_size(n, plan);
    BufferedSink buffered(output);
    CountingSink counted(buffered);
    Reader reader(source, n, control);
    if (!n) {
        BitWriterMSB bw(counted);
        bw.put('B', 8);
        bw.put('Z', 8);
        bw.put('h', 8);
        bw.put('9', 8);
        bw.put(0x177245u, 24);
        bw.put(0x385090u, 24);
        bw.put(0, 32);
        bw.finish();
        buffered.finish();
        if (counted.written != total)
            throw Error("internal");
        return reader.finish();
    }
    for (std::uint64_t s = 0; s < plan.extra_streams; ++s) {
        control.check();
        if (!reader.available())
            throw Error("internal");
        auto b = *reader.data();
        reader.consume(1);
        BitWriterMSB bw(counted);
        bw.put('B', 8);
        bw.put('Z', 8);
        bw.put('h', 8);
        bw.put('9', 8);
        std::uint32_t stream_crc = 0;
        write_bz2_block(bw, b, stream_crc, true);
        bw.put(0x177245u, 24);
        bw.put(0x385090u, 24);
        bw.put(stream_crc, 32);
        bw.finish();
    }
    if (plan.extra_streams < n) {
        auto rem = n - plan.extra_streams;
        auto rem_fat = plan.fat_blocks - plan.extra_streams;
        BitWriterMSB bw(counted);
        bw.put('B', 8);
        bw.put('Z', 8);
        bw.put('h', 8);
        bw.put('9', 8);
        std::uint32_t stream_crc = 0;
        for (std::uint64_t i = 0; i < rem; ++i) {
            control.check();
            if (!reader.available())
                throw Error("internal");
            auto b = *reader.data();
            reader.consume(1);
            write_bz2_block(bw, b, stream_crc, i < rem_fat);
        }
        bw.put(0x177245u, 24);
        bw.put(0x385090u, 24);
        bw.put(stream_crc, 32);
        bw.finish();
    }
    buffered.finish();
    if (counted.written != total)
        throw Error("internal");
    return reader.finish();
}
Bytes encode_bzip2(const Bytes &input, const EncodingPlan &plan, const Control &control) {
    MemorySource source(input);
    VectorSink sink;
    stream_bzip2(source, input.size(), plan, sink, control);
    return std::move(sink.data);
}

// ============ Data-Adaptive, Single-Block Adversarial Encoders ============
namespace {
class BitWriterAdaptive {
  public:
    Bytes out;
    void put(std::uint32_t v, unsigned bits) {
        buf_ |= static_cast<std::uint64_t>(v) << cnt_;
        cnt_ += bits;
        while (cnt_ >= 8) {
            out.push_back(static_cast<std::uint8_t>(buf_ & 0xffu));
            buf_ >>= 8;
            cnt_ -= 8;
        }
    }
    void put_rev(std::uint32_t v, unsigned bits) {
        std::uint32_t r = 0;
        for (unsigned i = 0; i < bits; ++i) {
            r = (r << 1) | (v & 1u);
            v >>= 1;
        }
        put(r, bits);
    }
    Bytes finish() {
        if (cnt_) {
            out.push_back(static_cast<std::uint8_t>(buf_ & 0xffu));
            buf_ = 0;
            cnt_ = 0;
        }
        return std::move(out);
    }

  private:
    std::uint64_t buf_ = 0;
    unsigned cnt_ = 0;
};
struct AdaptiveRangeEncoder {
    Bytes out;
    std::uint64_t low = 0;
    std::uint32_t range = 0xffffffffu;
    std::uint8_t cache = 0;
    std::uint64_t cache_size = 1;
    void shift_low() {
        if (low < 0xff000000ull || (low >> 32) != 0) {
            auto carry = static_cast<std::uint8_t>(low >> 32);
            auto temp = cache;
            do {
                out.push_back(static_cast<std::uint8_t>(temp + carry));
                temp = 0xff;
            } while (--cache_size != 0);
            cache = static_cast<std::uint8_t>((low >> 24) & 0xffu);
        }
        ++cache_size;
        low = (low & 0x00ffffffull) << 8;
    }
    void bit(std::uint16_t &prob, unsigned b) {
        auto bound = (range >> 11) * prob;
        if (b == 0) {
            range = bound;
            prob = static_cast<std::uint16_t>(prob + ((2048u - prob) >> 5));
        } else {
            low += bound;
            range -= bound;
            prob = static_cast<std::uint16_t>(prob - (prob >> 5));
        }
        if (range < (1u << 24)) {
            range <<= 8;
            shift_low();
        }
    }
    void direct(std::uint32_t v, unsigned bits) {
        for (int i = static_cast<int>(bits) - 1; i >= 0; --i) {
            range >>= 1;
            if ((v >> i) & 1u)
                low += range;
            if (range < (1u << 24)) {
                range <<= 8;
                shift_low();
            }
        }
    }
    void tree(std::uint16_t *probs, unsigned num_bits, unsigned symbol) {
        unsigned m = 1;
        for (int i = static_cast<int>(num_bits) - 1; i >= 0; --i) {
            unsigned b = (symbol >> i) & 1u;
            bit(probs[m], b);
            m = (m << 1) | b;
        }
    }
    void tree_rev(std::uint16_t *probs, unsigned num_bits, unsigned symbol) {
        unsigned m = 1;
        for (unsigned i = 0; i < num_bits; ++i) {
            unsigned b = symbol & 1u;
            bit(probs[m], b);
            m = (m << 1) | b;
            symbol >>= 1;
        }
    }
    void flush() {
        for (int i = 0; i < 5; ++i)
            shift_low();
    }
};
} // namespace

// 1. Single-Block DEFLATE Fixed-Huffman Anti-LZ77 (BTYPE=01, zero custom Huffman tables):
// Searches for the farthest 3-byte match in [24577..32768] (25 bits > 3*8 = 24 bits for ASCII!).
Bytes encode_deflate_anti_lz77(const Bytes &in, const Control &control) {
    BitWriterAdaptive bw;
    bw.put(1, 1); // BFINAL = 1
    bw.put(1, 2); // BTYPE = 01 (Fixed Huffman)
    const std::size_t n = in.size();
    std::unordered_map<std::uint32_t, std::vector<std::size_t>> table;
    table.reserve(n / 2 + 16);
    auto tri = [&](std::size_t i) -> std::uint32_t {
        return (static_cast<std::uint32_t>(in[i]) << 16) |
               (static_cast<std::uint32_t>(in[i + 1]) << 8) | in[i + 2];
    };
    std::size_t i = 0;
    while (i < n) {
        if (!(i & 0x3fff))
            control.check();
        bool matched = false;
        if (i >= 24577 && i + 3 <= n && in[i] <= 143 && in[i + 1] <= 143 && in[i + 2] <= 143) {
            auto it = table.find(tri(i));
            if (it != table.end()) {
                for (auto p : it->second) {
                    std::size_t d = i - p;
                    if (d >= 24577 && d <= 32768) {
                        bw.put_rev(1u, 7);  // len = 3 (sym 257)
                        bw.put_rev(29u, 5); // dist sym 29 (24577..32768)
                        bw.put(static_cast<std::uint32_t>(d - 24577), 13);
                        for (std::size_t k = 0; k < 3 && i + k + 3 <= n; ++k)
                            table[tri(i + k)].push_back(i + k);
                        i += 3;
                        matched = true;
                        break;
                    }
                }
            }
        }
        if (!matched) {
            auto b = in[i];
            if (b <= 143)
                bw.put_rev(0x30u + b, 8);
            else
                bw.put_rev(0x190u + (b - 144u), 9);
            if (i + 3 <= n)
                table[tri(i)].push_back(i);
            ++i;
        }
    }
    bw.put_rev(0u, 7); // EOB (sym 256)
    return bw.finish();
}

// 2. Single-Block DEFLATE Data-Adaptive Anti-Huffman (BTYPE=10, zero block splitting):
// Counts real symbol frequencies, forces all present bytes + EOB to 15-bit leaves,
// and fills remaining Kraft mass with unused symbols at shallow depths (1..14).
Bytes encode_deflate_anti_huffman(const Bytes &in, const Control &control) {
    control.check();
    std::array<std::uint64_t, 256> freq{};
    for (auto b : in)
        ++freq[b];
    std::vector<unsigned> present, absent;
    for (unsigned b = 0; b < 256; ++b)
        (freq[b] ? present : absent).push_back(b);
    std::vector<unsigned> lengths(286, 0);
    for (auto b : present)
        lengths[b] = 15;
    lengths[256] = 15;
    unsigned room = 32768u - static_cast<unsigned>(present.size() + 1);
    std::vector<unsigned> fillers;
    for (unsigned s = 257; s < 286; ++s)
        fillers.push_back(s);
    for (auto b : absent)
        fillers.push_back(b);
    std::size_t fi = 0;
    for (unsigned w = 1; w <= 15 && room; ++w) {
        unsigned weight = 1u << (15 - w);
        while (room >= weight && fi < fillers.size()) {
            lengths[fillers[fi++]] = w;
            room -= weight;
        }
    }
    while (lengths.size() > 257 && lengths.back() == 0)
        lengths.pop_back();
    if (kraft(lengths, 15) != 32768)
        throw Error("internal");
    auto lit_codes = codes(lengths);
    std::vector<unsigned> cl(19, 5);
    std::fill(cl.begin(), cl.begin() + 13, 4);
    auto cl_codes = codes(cl);
    BitWriterAdaptive bw;
    bw.put(1, 1);
    bw.put(2, 2);
    bw.put(static_cast<std::uint32_t>(lengths.size() - 257), 5);
    bw.put(0, 5);
    bw.put(15, 4);
    constexpr unsigned order[] = {16, 17, 18, 0, 8,  7, 9,  6, 10, 5,
                                  11, 4,  12, 3, 13, 2, 14, 1, 15};
    for (auto sym : order)
        bw.put(cl[sym], 3);
    for (auto l : lengths)
        bw.put(cl_codes[l].value, cl_codes[l].size);
    bw.put(cl_codes[1].value, cl_codes[1].size);
    for (std::size_t i = 0; i < in.size(); ++i) {
        if (!(i & 0x3fff))
            control.check();
        auto c = lit_codes[in[i]];
        bw.put(c.value, c.size);
    }
    bw.put(lit_codes[256].value, lit_codes[256].size);
    return bw.finish();
}

// 3. Single-Block LZMA Anti-LZ77 + Context Mismatch (lc=0, lp=4, pb=4, standalone .lzma):
// One single LZMA stream (zero chunk splitting, zero state resets!) that deliberately hunts
// for the FARTHEST 2-byte match in a 4 MiB sliding window, emitting standard .lzma format.
Bytes encode_lzma_anti_lz77(const Bytes &in, const Control &control) {
    constexpr unsigned lc = 0, lp = 4, pb = 4;
    constexpr unsigned pos_states = 1u << pb;
    constexpr unsigned lp_mask = (1u << lp) - 1u;
    constexpr unsigned pb_mask = (1u << pb) - 1u;
    constexpr std::uint32_t dict_size = 4u << 20;

    AdaptiveRangeEncoder rc;
    std::array<std::uint16_t, 12 * pos_states> is_match{};
    std::array<std::uint16_t, 12> is_rep{};
    std::vector<std::uint16_t> lit_probs((1u << (lc + lp)) * 0x300, 1024);
    std::uint16_t len_choice = 1024;
    std::array<std::array<std::uint16_t, 8>, pos_states> len_low{};
    std::array<std::array<std::uint16_t, 64>, 4> pos_slot{};
    std::array<std::uint16_t, 128> pos_decoders{};
    std::array<std::uint16_t, 16> pos_align{};

    is_match.fill(1024);
    is_rep.fill(1024);
    for (auto &a : len_low)
        a.fill(1024);
    for (auto &a : pos_slot)
        a.fill(1024);
    pos_decoders.fill(1024);
    pos_align.fill(1024);

    std::vector<std::int64_t> first_pos(65536, -1);
    unsigned state = 0;
    std::uint32_t rep0 = 0;
    const std::size_t n = in.size();
    auto get_pos_slot = [](std::uint32_t dist) -> unsigned {
        if (dist < 4)
            return dist;
        unsigned bit = 0;
        for (std::uint32_t t = dist; t >>= 1;)
            ++bit;
        return (bit << 1) + ((dist >> (bit - 1)) & 1u);
    };
    std::size_t i = 0;
    while (i < n) {
        if (!(i & 0x3fff))
            control.check();
        unsigned pos_state = static_cast<unsigned>(i & pb_mask);
        bool do_match = false;
        std::uint32_t match_dist = 0;
        if (i + 2 <= n) {
            auto bg = static_cast<std::uint16_t>((in[i] << 8) | in[i + 1]);
            auto fp = first_pos[bg];
            if (fp >= 0) {
                std::size_t dist = i - static_cast<std::size_t>(fp);
                if (dist >= 16 && dist <= dict_size) {
                    do_match = true;
                    match_dist = static_cast<std::uint32_t>(dist - 1);
                }
            }
        }
        if (do_match) {
            rc.bit(is_match[state * pos_states + pos_state], 1);
            rc.bit(is_rep[state], 0);
            rc.bit(len_choice, 0);
            rc.tree(len_low[pos_state].data(), 3, 0);
            unsigned slot = get_pos_slot(match_dist);
            rc.tree(pos_slot[0].data(), 6, slot);
            if (slot >= 4) {
                unsigned footer_bits = (slot >> 1) - 1;
                std::uint32_t base = (2u | (slot & 1u)) << footer_bits;
                std::uint32_t reduced = match_dist - base;
                if (slot < 14)
                    rc.tree_rev(&pos_decoders[base - slot], footer_bits, reduced);
                else {
                    rc.direct(reduced >> 4, footer_bits - 4);
                    rc.tree_rev(pos_align.data(), 4, reduced & 0xfu);
                }
            }
            rep0 = match_dist;
            state = state < 7 ? 7 : 10;
            for (std::size_t k = 0; k < 2 && i + k + 2 <= n; ++k) {
                auto bg = static_cast<std::uint16_t>((in[i + k] << 8) | in[i + k + 1]);
                if (first_pos[bg] < 0)
                    first_pos[bg] = static_cast<std::int64_t>(i + k);
            }
            i += 2;
        } else {
            rc.bit(is_match[state * pos_states + pos_state], 0);
            unsigned lit_ctx = static_cast<unsigned>(i & lp_mask);
            std::uint16_t *probs = &lit_probs[lit_ctx * 0x300];
            std::uint8_t sym = in[i];
            if (state >= 7) {
                std::uint8_t match_byte = in[i - (rep0 + 1)];
                unsigned context = 1;
                bool matched = true;
                for (int b = 7; b >= 0; --b) {
                    unsigned bit = (sym >> b) & 1u;
                    if (matched) {
                        unsigned mbit = (match_byte >> b) & 1u;
                        rc.bit(probs[((1u + mbit) << 8) + context], bit);
                        context = (context << 1) | bit;
                        if (mbit != bit)
                            matched = false;
                    } else {
                        rc.bit(probs[context], bit);
                        context = (context << 1) | bit;
                    }
                }
            } else {
                unsigned context = 1;
                for (int b = 7; b >= 0; --b) {
                    unsigned bit = (sym >> b) & 1u;
                    rc.bit(probs[context], bit);
                    context = (context << 1) | bit;
                }
            }
            state = state < 4 ? 0 : (state < 10 ? state - 3 : state - 6);
            if (i + 2 <= n) {
                auto bg = static_cast<std::uint16_t>((in[i] << 8) | in[i + 1]);
                if (first_pos[bg] < 0)
                    first_pos[bg] = static_cast<std::int64_t>(i);
            }
            ++i;
        }
    }
    rc.flush();
    // Standard LZMA_ALONE (.lzma) 13-byte header: props(216) + dict_size(4 MiB) + unpacked_size(8B LE)
    Bytes file;
    file.reserve(13 + rc.out.size());
    file.push_back(static_cast<std::uint8_t>((pb * 5 + lp) * 9 + lc));
    le(file, dict_size, 4);
    le(file, n, 8);
    append(file, rc.out);
    return file;
}

// 4. Single-Meta-Block Reverse-Brotli (RFC 7932, .br / .tar.br):
// Reverses modern Brotli's Block-Type Switching (NBLTYPESL=14, 1-byte literal block length)
// combined with Data-Adaptive Anti-Huffman (1 single literal tree, zero unused trees!).
// Achieves ~587.5% inside ONE single Meta-Block (up to 16 MiB/block, zero equal-length mapping).
namespace {
void brotli_write_complex_prefix(BitWriterAdaptive &bw, const std::vector<unsigned> &lengths) {
    // RFC 7932 Sec 3.5 static CL code-length table: 0->00, 4->01, 3->10, 2->011, 1->0111, 5->1111
    static constexpr std::uint32_t cl_val[6] = {0b00, 0b0111, 0b011, 0b10, 0b01, 0b1111};
    static constexpr unsigned cl_bits[6] = {2, 4, 3, 2, 2, 4};
    static constexpr unsigned cl_order[18] = {1,  2,  3,  4,  0,  5,  17, 6,  16,
                                              7,  8,  9,  10, 11, 12, 13, 14, 15};
    bw.put(0, 2); // HSKIP = 0
    std::vector<unsigned> cl_lens(18, 0);
    for (unsigned i = 0; i < 16; ++i)
        cl_lens[i] = 4;
    unsigned ksum = 0;
    for (auto sym : cl_order) {
        unsigned l = cl_lens[sym];
        bw.put(cl_val[l], cl_bits[l]);
        if (l) {
            ksum += 32u >> l;
            if (ksum == 32u)
                break;
        }
    }
    auto cl_codes = codes(cl_lens);
    unsigned sym_ksum = 0;
    for (auto l : lengths) {
        auto c = cl_codes[l];
        bw.put(c.value, c.size);
        if (l) {
            sym_ksum += 32768u >> l;
            if (sym_ksum == 32768u)
                break;
        }
    }
    if (sym_ksum != 32768u)
        throw Error("internal");
}
std::vector<unsigned> brotli_deep_tree(unsigned alphabet_size,
                                       const std::vector<unsigned> &deep_syms) {
    std::vector<unsigned> lens(alphabet_size, 0);
    std::vector<bool> is_deep(alphabet_size, false);
    for (auto s : deep_syms) {
        lens[s] = 15;
        is_deep[s] = true;
    }
    unsigned room = 32768u - static_cast<unsigned>(deep_syms.size());
    std::vector<unsigned> others;
    others.reserve(alphabet_size - deep_syms.size());
    for (unsigned s = 0; s < alphabet_size; ++s)
        if (!is_deep[s])
            others.push_back(s);
    std::size_t oi = 0;
    for (unsigned w = 1; w <= 15 && room; ++w) {
        unsigned wt = 1u << (15 - w);
        while (room >= wt && oi < others.size()) {
            lens[others[oi++]] = w;
            room -= wt;
        }
    }
    if (room != 0)
        throw Error("internal");
    return lens;
}
} // namespace

Bytes encode_brotli_reverse(const Bytes &in, const Control &control) {
    control.check();
    BitWriterAdaptive bw;
    bw.put(0, 1); // WBITS = 16
    if (in.empty()) {
        bw.put(1, 1); // ISLAST = 1
        bw.put(1, 1); // ISLASTEMPTY = 1
        return bw.finish();
    }
    static constexpr std::uint32_t ins_base[24] = {
        0,   1,   2,   3,   4,   5,    6,    8,    10,   14,   18,   26,
        34,  50,  66,  98,  130, 194,  322,  578,  1090, 2114, 6210, 22594};
    static constexpr unsigned ins_extra[24] = {0, 0, 0, 0, 0, 0, 1,  1,  2,  2,  3,  3,
                                               4, 4, 5, 5, 6, 7, 8,  9,  10, 12, 14, 24};
    constexpr std::size_t max_meta = 16u * 1024u * 1024u; // 16 MiB max RFC 7932 meta-block
    constexpr unsigned NBLTYPESL = 14;
    auto btype_l_lens = brotli_deep_tree(NBLTYPESL + 2, {1});
    auto btype_l_codes = codes(btype_l_lens);
    auto blen_l_lens = brotli_deep_tree(26, {0});
    auto blen_l_codes = codes(blen_l_lens);

    std::size_t offset = 0;
    while (offset < in.size()) {
        control.check();
        std::size_t n = std::min(max_meta, in.size() - offset);
        bool is_last = (offset + n == in.size());
        bw.put(is_last ? 1u : 0u, 1);
        if (is_last)
            bw.put(0, 1); // ISLASTEMPTY = 0
        std::uint32_t mlen_m1 = static_cast<std::uint32_t>(n - 1);
        if (mlen_m1 <= 0xffffu) {
            bw.put(0, 2);
            bw.put(mlen_m1, 16);
        } else if (mlen_m1 <= 0xfffffu) {
            bw.put(1, 2);
            bw.put(mlen_m1, 20);
        } else {
            bw.put(2, 2);
            bw.put(mlen_m1, 24);
        }
        if (!is_last)
            bw.put(0, 1); // ISUNCOMPRESSED = 0

        // NBLTYPESL = 14 (1 + 011 + 5)
        bw.put(1, 1);
        bw.put(3, 3);
        bw.put(NBLTYPESL - 9, 3);
        brotli_write_complex_prefix(bw, btype_l_lens);
        brotli_write_complex_prefix(bw, blen_l_lens);
        // Initial literal block length = 1
        bw.put(blen_l_codes[0].value, blen_l_codes[0].size);
        bw.put(0, 2);

        bw.put(0, 1); // NBLTYPESI = 1
        bw.put(0, 1); // NBLTYPESD = 1
        bw.put(0, 2); // NPOSTFIX = 0
        bw.put(0, 4); // NDIRECT = 0
        for (unsigned k = 0; k < NBLTYPESL; ++k)
            bw.put(0, 2); // context mode = LSB6
        bw.put(0, 1);     // NTREESL = 1 (zero unused literal trees!)
        bw.put(0, 1);     // NTREESD = 1

        // Data-adaptive frequency-inverted literal tree: top 241 bytes at depth 15,
        // remaining 15 rarest/absent bytes absorb Kraft mass at shallow depths.
        std::array<std::uint64_t, 256> freq{};
        for (std::size_t i = 0; i < n; ++i)
            ++freq[in[offset + i]];
        std::array<unsigned, 256> order{};
        for (unsigned b = 0; b < 256; ++b)
            order[b] = b;
        std::stable_sort(order.begin(), order.end(),
                         [&](unsigned a, unsigned b) { return freq[a] > freq[b]; });
        // Put all present bytes at depth 15. If all/nearly-all 256 bytes appear,
        // upgrade only the rarest bytes from depth 15 to shallower depths using (2^(15-w)-1)
        // so EVERY present byte is guaranteed a valid non-zero code!
        std::vector<unsigned> lit_lens(256, 0);
        unsigned present_cnt = 0;
        for (unsigned b = 0; b < 256; ++b)
            if (freq[b]) {
                lit_lens[b] = 15;
                ++present_cnt;
            }
        unsigned room = 32768u - present_cnt;
        // First absorb room using absent symbols (weight 2^(15-w))
        std::size_t idx_abs = 255;
        for (unsigned w = 1; w <= 15 && room; ++w) {
            unsigned wt = 1u << (15 - w);
            while (room >= wt && idx_abs < 256 && freq[order[idx_abs]] == 0) {
                lit_lens[order[idx_abs]] = w;
                room -= wt;
                if (idx_abs == 0)
                    break;
                --idx_abs;
            }
        }
        // If room remains (all 256 bytes present!), upgrade rarest present bytes from 15 -> w
        std::size_t idx_rare = 255;
        while (idx_rare > 0 && lit_lens[order[idx_rare]] != 15)
            --idx_rare;
        for (unsigned w = 1; w < 15 && room; ++w) {
            unsigned gain = (1u << (15 - w)) - 1u;
            while (room >= gain) {
                lit_lens[order[idx_rare--]] = w;
                room -= gain;
            }
        }
        if (room != 0)
            throw Error("internal");
        brotli_write_complex_prefix(bw, lit_lens);
        auto lit_codes = codes(lit_lens);

        unsigned ins_code = 23;
        for (unsigned k = 0; k < 24; ++k) {
            if (n >= ins_base[k] && n < ins_base[k] + (1ull << ins_extra[k])) {
                ins_code = k;
                break;
            }
        }
        unsigned cmd_sym = ins_code < 8 ? ins_code * 8
                                        : (ins_code < 16 ? 256 + (ins_code - 8) * 8
                                                         : 448 + (ins_code - 16) * 8);
        // Simple 1-symbol Insert-and-Copy tree & 1-symbol Distance tree
        bw.put(1, 2);
        bw.put(0, 2);
        bw.put(cmd_sym, 10);
        bw.put(1, 2);
        bw.put(0, 2);
        bw.put(0, 6);
        // Emit the 1 command's insert extra bits
        if (ins_extra[ins_code])
            bw.put(static_cast<std::uint32_t>(n - ins_base[ins_code]), ins_extra[ins_code]);

        auto sw = btype_l_codes[1];
        auto bl = blen_l_codes[0];
        for (std::size_t i = 0; i < n; ++i) {
            if (!(i & 0x3fff))
                control.check();
            if (i > 0) {
                bw.put(sw.value, sw.size);
                bw.put(bl.value, bl.size);
                bw.put(0, 2);
            }
            auto lc = lit_codes[in[offset + i]];
            bw.put(lc.value, lc.size);
        }
        offset += n;
    }
    return bw.finish();
}
} // namespace evihcra
