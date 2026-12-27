# The Černý (1969) conjecture holds for quasi-Eulerian automata of degree one

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Overview

We prove that every synchronizing quasi-Eulerian automaton of degree one has a reset word of length at most (n - 1)^2 (attained by the Černý automata), establish the same bound for every synchronizing automaton whose transition matrix, for some positive letter weights summing to one, has a positive stationary vector constant off one state, and prove the bound for synchronizing degree-two quasi-Eulerian automata that are not strongly connected, have a congruence block of exceptional states, or belong to 46 of the 49 binary strongly connected configurations (covering 12 of 14 classes).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_cerny-1969-conjecture-quasi-eulerian/tree/v4.50/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-11-29-000015` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000015&version=1 registers 9 selected statements, covering Theorems 3.1, 4.1 including attainment, 5.1, and 5.9, both bounds of Proposition 5.6, and the counts of 46 out of 49 configurations and 12 out of 14 classes, on tag https://github.com/david44hello/paper_cerny-1969-conjecture-quasi-eulerian/tree/v4.51/lean ). All 167 checked statements (Theorems 3.1, 4.1 including attainment, 5.1, and 5.9, Propositions 5.6 and 5.14 with all finite cases proved directly in Lean, and the supporting propositions, corollary, lemmas, examples, and in-text claims of Sections 1–5) are proved under their stated hypotheses using only Lean's three standard axioms (the open questions in Section 6 lie outside this formalization). In the separate count for Lemma 5.7(a), Lean takes as given the paper’s deduction that each remaining ordinary target receives exactly one edge labelled c. The Lean proof of Lemma 5.7(a) itself uses only a lower bound and proves it independently.

## Preprint & Timestamp Proofs

- **Preprint (v5, 21 pages):** [`paper/quasi_eulerian_cerny_v5.pdf`](paper/quasi_eulerian_cerny_v5.pdf) · LaTeX source [`paper/quasi_eulerian_cerny_v5.tex`](paper/quasi_eulerian_cerny_v5.tex)
- **Permanent record:** https://mathpreprints.org/CWSMR.CAPNH
- **Hexagon Math:** https://hexagonmath.org/2611.00635
- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.23609639
- **Zenodo (v5):** https://doi.org/10.5281/zenodo.25551198
- **Timestamp proofs:** https://github.com/david44hello/paper_cerny-1969-conjecture-quasi-eulerian/tree/main/timestamps
- **Checksums:** [`SHA256SUMS`](SHA256SUMS)

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization and supporting repository code on `main`:** Copyright (C) Dave Goel 2026. Licensed under Apache-2.0 (see repository [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4.52`** — [`timestamps/v4.52/TIMESTAMP_PROOF.md`](timestamps/v4.52/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4.52/SHA256SUMS.txt`](timestamps/v4.52/SHA256SUMS.txt) (77 files: PDF, source archive, lean/, supplemental files) | RFC 3161 (DigiCert): `2026-12-20 23:41:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980993** (`2026-12-20 23:48:41 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:10:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
