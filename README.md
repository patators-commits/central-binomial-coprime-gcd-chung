# Central Binomial Coprime-Band GCDs: Universal Lower Bound, Refutation of Chung's Odd-Row Conjecture, and Structural Reductions

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25633702.svg)](https://doi.org/10.5281/zenodo.25633702)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization studying the coprime central-band greatest common divisor `gcdCoprimeBand n` introduced by Chan-Liang Chung (*On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*, [`arXiv:2612.11603`](https://arxiv.org/abs/2612.11603), December 2026), using the exact definitions of [`FormalConjectures/Arxiv/2612.11603/CentralBinomialGcd.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2612.11603/CentralBinomialGcd.lean).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`CentralBinomialGcd.lower_not_prime_pow`** — for every non-prime-power `n ≥ 2`, `n * distinguishedPrime n ∣ gcdCoprimeBand n` (when the coprime band is empty, such as at `n = 6` where `{2, 3, 4}` has no elements coprime to `6`, `Finset.gcd` on `ℕ` is defined as `0`, so divisibility holds automatically in such rows).
2. **`CentralBinomialGcd.gcdCoprimeBand_odd_false`** — exact logical negation refuting Chung's Conjecture 5.2 (`gcdCoprimeBand_odd`).
3. **`CentralBinomialGcd.explicit_odd_counterexample_4782975`** — certifies `n = 3^14 + 6 = 4782975` (`soule = 4`, `distinguishedPrime = 4782971`), proving `9 ∣ gcdCoprimeBand 4782975` and `¬ 9 ∣ 4782975 * distinguishedPrime 4782975`.
4. **`CentralBinomialGcd.two_pow_add_two_soule_and_lower`** — for all `r > 0` with `r % 6 = 0` (Conjecture 5.3), proves `soule (2^r + 2) = 2` and `2^(r + 2) + 8 ∣ gcdCoprimeBand (2^r + 2)`.
5. **`CentralBinomialGcd.largest_prime_power_gt_soule_iff_endpoints`** — proves that Conjecture 5.1 (`soule _ < q ^ s`) holds for all rows `n ≥ 2` if and only if it holds at right-endpoint rows `m ≥ 2` with `IsPrimePow (m + 1)`, where on both sides of the equivalence `q` ranges over primes other than the distinguished prime of the row and `q ^ s` is the largest positive power of `q` at most that row.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
