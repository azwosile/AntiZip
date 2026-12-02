// Modified in AntiZip (2026, azwosile) — derivative of Henglie/Evihcra (Apache-2.0).
#include "evihcra/core.hpp"
#include <cmath>
#include <iostream>
#include <limits>
#include <fstream>
#include <chrono>
using namespace evihcra;
void check(bool value, const char *message) {
    if (!value)
        throw std::runtime_error(message);
}
int main() {
    try {
        Bytes sample{'1', '2', '3', '4', '5', '6', '7', '8', '9'};
        check(crc32(sample) == 0xcbf43926, "CRC32 standard check value");
        check(adler32(sample) == 0x091e01de, "Adler32 independent vector");
        // Maximum: one fat block per byte, 2316 bits each (2286-bit header,
        // 15-bit literal, 15-bit end-of-block).
        auto p = plan_deflate(4096, 0, 4096, true, false);
        check(p.packed_size == 4096 * 2316 / 8 && p.fat_blocks == 4096,
              "Reference maximum stream size");
        check(encode_deflate(Bytes(4096, 42), p).size() == p.packed_size, "Maximum length");
        auto lean = plan_deflate(4096, 4096 * 1402 / 8, 4096, false, false);
        check(lean.packed_size == 717824 && !lean.fat_blocks,
              "Lean books still reach 1402 bits/byte");
        auto beyond = plan_deflate(4096, 1000000, 4096, false, false);
        check(beyond.fat_blocks && beyond.packed_size == 1000000 &&
                  encode_deflate(Bytes(4096, 7), beyond).size() == 1000000,
              "Fat blocks land exactly past the lean reach");
        auto l = plan_lzma2(4096, 0, 4096, true, false);
        check(l.packed_size == 12 * 4096 + 1 && l.fat_blocks == 4096, "LZMA2 maximum length");
        check(encode_lzma2(Bytes(4096, 9), l).size() == l.packed_size, "LZMA2 maximum encodes");
        auto stored = encode_lzma2({0, 1, 255}, EncodingPlan{0, 3, 13});
        check(stored == Bytes({1, 0, 0, 0, 2, 0, 0, 1, 2, 0, 0, 255, 0}),
              "Nonempty LZMA2 chunk structure");
        auto packed = encode_lzma2({0, 1, 255}, plan_lzma2(3, 0, 3, true, false));
        check(packed.size() == 37 && packed[0] == 0xe0 && packed[12] == 0xc0 &&
                  packed[24] == 0xc0 && packed[4] == 5 && packed[5] == 93 && packed[6] == 0 &&
                  packed[36] == 0,
              "One-byte LZMA chunk structure");
        for (unsigned value = 0; value < 256; ++value)
            check(encode_lzma2({static_cast<std::uint8_t>(value)}, plan_lzma2(1, 0, 1, true, false))
                          .size() == 13,
                  "LZMA chunk size is independent of the byte");
        auto x = plan_xz(4096, 0, 4096, true, false);
        check(x.xz_blocks == 4096 && x.fat_blocks == 4096 && x.extra_streams == 4096 &&
                  xz_size(4096, x) == 4096 * 92,
              "xz maximum: one 92-B pure LZMA2 SHA-256 Stream per byte");
        auto xz = encode_xz(Bytes(4096, 3), x);
        check(xz.size() == xz_size(4096, x) && xz[7] == 0x0a, "xz maximum encodes with 4-filter SHA-256");
        for (double want : {4096.0 * 75, 4096.0 * 88})
            check(std::abs(static_cast<double>(xz_size(4096, plan_xz(4096, want, 0, false, false))) -
                           want) <= 60,
                  "xz multi-stream targets land close between 6200% and 11200%");
        // Multi-member GZIP (308 B/B = 30,800%)
        auto gz_max = plan_gzip(256, 0, 0, true, false);
        check(gz_max.extra_streams == 256 && gzip_size(256, gz_max) == 256 * 308,
              "gzip maximum: 308 B/B concatenated members");
        check(encode_gzip(Bytes(256, 0x5a), gz_max).size() == 256 * 308, "gzip maximum encodes");
        // BZIP2 anti-compression (517,787.5% single-stream, 519,200% multi-stream)
        auto bz_single = plan_bzip2(16, 0, 0, true, false, false);
        check(bz_single.extra_streams == 0 && bz_single.fat_blocks == 16 &&
                  encode_bzip2(Bytes(16, 0xab), bz_single).size() == bz_single.packed_size &&
                  bz_single.packed_size > 16 * 5175,
              "bzip2 single-stream maximum exceeds 5177 B/B");
        auto bz_multi = plan_bzip2(16, 0, 0, true, false, true);
        check(bz_multi.extra_streams == 16 && bz_multi.packed_size == 16 * 5194 &&
                  encode_bzip2(Bytes(16, 0xcd), bz_multi).size() == 16 * 5194,
              "bzip2 multi-stream maximum hits 5194 B/B");
        for (unsigned v = 0; v < 256; ++v)
            check(encode_bzip2({static_cast<std::uint8_t>(v)}, plan_bzip2(1, 0, 0, true, false, true))
                          .size() == 5194,
                  "bzip2 size is strictly independent of input byte value");
        check(encode_bzip2({}, plan_bzip2(0, 0, 0, false, false, true)).size() == 14,
              "Empty BZIP2 stream is 14 bytes");
        auto single = plan_xz(4096, 4096 * 2, 4096, false, false);
        check(single.xz_blocks == 1 && !single.fat_blocks &&
                  encode_xz(Bytes(4096, 1), single)[7] == 1,
              "Low xz targets keep one CRC32 Block");
        for (double want : {4096.0 * 9, 4096.0 * 30})
            check(
                std::abs(static_cast<double>(xz_size(4096, plan_xz(4096, want, 0, false, false))) -
                         want) <= 2,
                "xz targets land within two bytes");
        check(encode_lzma2({}, plan_lzma2(0, 0, 1, false, false)) == Bytes{0}, "Empty LZMA2 EOS");
        const auto large = (1ull << 32) + 257;
        auto unlimited = plan_deflate(large, 0, 0, true, false);
        check(unlimited.blocks == large, "No default block cap beyond 4 GiB");
        check(unlimited.packed_size == (large * 2316 + 7) / 8, "64-bit maximum planning");
        auto large_lzma = plan_lzma2(large, 0, 0, true, false);
        check(large_lzma.blocks == large && large_lzma.packed_size == 12 * large + 1,
              "LZMA2 large-file planning has no input cap");
        auto large_xz = plan_xz(large, 0, 0, true, false);
        check(large_xz.xz_blocks == large && xz_size(large, large_xz) > 62 * large,
              "xz large-file planning has no input cap");
        // Multi-stream XZ eliminates the 16 GiB single-stream Index limit!
        auto huge = 1ull << 33;
        auto uncap = plan_xz(huge, 0, 0, true, false);
        check(uncap.extra_streams == huge && xz_size(huge, uncap) == 92 * huge,
              "multi-stream xz scales past 2^33 without Index limit");
        // Single-stream Index beyond 16 GiB is still refused.
        EncodingPlan wrapped{0, huge, 12 * huge + huge, 0, huge, huge, 0};
        bool refused = false;
        try {
            xz_size(huge, wrapped);
        } catch (const Error &e) {
            refused = e.key == "size_overflow";
        }
        check(refused, "single-stream xz Index beyond 16 GiB is refused");
        auto vast = 1ull << 61;
        auto vast_size = xz_size(vast, plan_xz(vast, vast * 1.5, 0, false, false));
        check(vast_size > vast / 2 * 3 - 4096 && vast_size < vast / 2 * 3 + 4096,
              "xz planning near 2^61 bytes still works");
        auto multi = plan_xz(3000, 90000, 0, false, false);
        check(multi.xz_blocks > 1 &&
                  multi.packed_size == 12 * multi.fat_blocks +
                                           3 * (multi.blocks - multi.fat_blocks) + 3000 -
                                           multi.fat_blocks + multi.xz_blocks,
              "xz packed bytes count one end marker per Block");
        bool overflow = false;
        try {
            plan_deflate(std::numeric_limits<std::uint64_t>::max(), 0, 0, true, false);
        } catch (const Error &e) {
            overflow = e.key == "size_overflow";
        }
        check(overflow, "Unrepresentable sizes fail instead of wrapping");
        std::atomic_bool cancel{true};
        bool stopped = false;
        try {
            encode_deflate(sample, plan_deflate(9, 30, 100, false, false), {&cancel, {}});
        } catch (const Error &e) {
            stopped = e.key == "cancelled";
        }
        check(stopped, "Cancellation stops encoder");
        auto directory =
            fs::canonical(fs::temp_directory_path()) /
            fs::path("evihcra-core-" +
                     std::to_string(
                         std::chrono::high_resolution_clock::now().time_since_epoch().count()));
        fs::create_directory(directory);
        struct Cleanup {
            fs::path path;
            ~Cleanup() {
                std::error_code error;
                fs::remove_all(path, error);
            }
        } cleanup{directory};
        auto source = directory / "source.bin";
        {
            std::ofstream file(source, std::ios::binary);
            std::string data(256 * 1024, 'x');
            file.write(data.data(), data.size());
        }
        Options options;
        options.inputs = {source};
        options.output = directory / "changed.zip";
        bool mutated = false, detected = false;
        Control changing{nullptr, [&](std::uint64_t, std::uint64_t) {
                             if (!mutated) {
                                 mutated = true;
                                 std::ofstream file(source, std::ios::binary | std::ios::app);
                                 file.put('y');
                             }
                         }};
        try {
            create_archive(options, changing);
        } catch (const Error &e) {
            detected = e.key == "source_changed";
        }
        check(mutated && detected && !fs::exists(options.output),
              "Source changes reject the partial archive");
        for (const auto &item : fs::directory_iterator(directory))
            check(item.path() == source, "Source-change failure leaves no temporary output");
        options.output = directory / "cancelled.zip";
        cancel = false;
        stopped = false;
        Control cancel_later{&cancel, [&](std::uint64_t, std::uint64_t) { cancel = true; }};
        try {
            create_archive(options, cancel_later);
        } catch (const Error &e) {
            stopped = e.key == "cancelled";
        }
        check(stopped && !fs::exists(options.output),
              "Cancellation removes partially written archive");
        for (const auto &item : fs::directory_iterator(directory))
            check(item.path() == source, "Cancellation leaves no temporary output");
        // A document's ratio denominator is the original ZIP file size, whereas
        // progress must count the decoded part bytes actually being processed.
        auto parts = directory / "parts";
        fs::create_directories(parts / "_rels");
        fs::create_directories(parts / "word");
        for (auto name : {"[Content_Types].xml", "_rels/.rels", "word/document.xml"}) {
            std::ofstream file(parts / name, std::ios::binary);
            file << std::string(16385, 'x');
        }
        Options document;
        document.inputs = {parts / "[Content_Types].xml", parts / "_rels", parts / "word"};
        document.output = directory / "source.docx";
        document.pure = true;
        create_archive(document);
        document.inputs = {document.output};
        document.output = directory / "repacked.docx";
        document.format = "docx";
        std::uint64_t last_done = 0, last_total = 0;
        unsigned callbacks = 0;
        Control progress{nullptr, [&](std::uint64_t done, std::uint64_t total) {
                             check(done <= total && done >= last_done,
                                   "Office progress is bounded and monotonic");
                             check(!callbacks || total == last_total,
                                   "Office progress has a stable denominator");
                             last_done = done;
                             last_total = total;
                             ++callbacks;
                         }};
        auto doc_plan = create_archive(document, progress);
        check(doc_plan.source_size != doc_plan.stream_size && callbacks &&
                  last_done == doc_plan.stream_size && last_total == doc_plan.stream_size,
              "Office progress finishes at decoded part bytes, not document file bytes");
        // Data-adaptive single-block adversarial encoders
        Bytes text_rep;
        for (int k = 0; k < 4000; ++k) {
            const char *s = "Evihcra anti-LZ77 single-block test\n";
            text_rep.insert(text_rep.end(), s, s + 36);
        }
        auto al77 = encode_deflate_anti_lz77(text_rep);
        auto ahuf = encode_deflate_anti_huffman(text_rep);
        auto lz77 = encode_lzma_anti_lz77(text_rep);
        check(al77.size() > text_rep.size(), "Fixed-Huffman Anti-LZ77 expands past 100%");
        check(ahuf.size() > text_rep.size() * 18 / 10, "Adaptive Anti-Huffman exceeds 180% in 1 block");
        check(lz77.size() > 13 && lz77[0] == 216, "LZMA Anti-LZ77 emits valid .lzma header");
        auto br = encode_brotli_reverse(text_rep);
        check(br.size() > text_rep.size() * 58 / 10, "Reverse-Brotli exceeds 580% in 1 meta-block");
        check(encode_brotli_reverse({}).size() == 1, "Empty Brotli stream is 1 byte");
                check(json_escape("a\n\"\\") == "a\\u000a\\\"\\\\", "JSON escaping");
        std::cout << "Core invariants passed\n";
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
