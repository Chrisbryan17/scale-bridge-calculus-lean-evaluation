# Scale-Bridge Calculus (SBC) in Lean

A source-available mathematical research artifact by Christopher Bryan. This file formalizes finite-scale increments, finite slopes, exact transport identities, asymptotic bridges to first- and second-order differentiation, directional and multivariate extensions, and connections to standard classical differentiation and integration.

It is a Lean formalization built on mathlib, not a replacement for classical calculus or a claim of mathematical novelty. The documented results retain all their stated hypotheses. It is not a polished general-purpose library.

## Independently reproduced December 25, 2026

- The original 1,576-line source is preserved byte-for-byte, as identified by SHA-256 in MANIFEST.json.
- Lean 4.29.0-rc8, commit `513160ea59dfd60defec325636bbc5215a8a6e7e`; mathlib4 commit `4933b980c2aa7e78c8102ee2c8afaaf0fb790c37`.
- The original compiles successfully with no emitted warnings or errors in the isolated Linux environment.
- The separate declared-theorem axiom audit is recorded in `axiom-audit.log` and independently reproducible with `verify.sh`.

## Reproduce

Install the official Lean 4.29.0-rc8 release with its lean and lake on PATH. Clone the public mathlib4 repository at the specified commit and obtain its matching cache using standard mathlib instructions. Then run:

```sh
bash verify.sh /absolute/path/to/pinned/mathlib4
```

The verifier checks the exact source bytes, compiler commit, mathlib HEAD, full compilation and all 145 explicit theorem/lemma axiom reports. No upstream dependencies are bundled.

See NOTICE.md and LICENSE for evaluation-only terms; upstream mathlib remains independently licensed.
