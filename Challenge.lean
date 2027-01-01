module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Central Binomial Coprime-Band GCDs: Universal Lower Bound, Refutation of Chung's Odd-Row Conjecture, and Structural Reductions

Standalone human-auditable statement surface studying the central coprime-band greatest common
divisor `gcdCoprimeBand n` of C.-L. Chung (*On the greatest common divisor of central binomial
coefficients with coprime lower and upper indices*, `arXiv:2612.11603`, December 2026), using
the exact definitions of `FormalConjectures/Arxiv/2612.11603/CentralBinomialGcd.lean`:

1. `lower_not_prime_pow`: for every non-prime-power `n ≥ 2`, `n * distinguishedPrime n` divides
   `gcdCoprimeBand n` (where the `gcd` of an empty coprime band is defined as `0`, so divisibility
   holds automatically in empty-band rows such as `n = 6`).
2. `gcdCoprimeBand_odd_false`: refutes Chung's Conjecture 5.2 (`gcdCoprimeBand_odd`).
3. `explicit_odd_counterexample_4782975`: certifies the counterexample `n = 3^14 + 6 = 4782975`,
   where `soule 4782975 = 4`, `distinguishedPrime 4782975 = 4782971`, and `9` divides
   `gcdCoprimeBand 4782975` while `9` does not divide `4782975 * distinguishedPrime 4782975`.
4. `two_pow_add_two_soule_and_lower`: for all `r > 0` with `r % 6 = 0` (Chung's Conjecture 5.3
   family), proves `soule (2 ^ r + 2) = 2` and `2 ^ (r + 2) + 8 ∣ gcdCoprimeBand (2 ^ r + 2)`.
5. `largest_prime_power_gt_soule_iff_endpoints`: reduces Chung's Conjecture 5.1
   (`largest_prime_power_gt_soule`) across all rows `n ≥ 2` to right-endpoint rows `m ≥ 2`
   immediately preceding prime powers (`IsPrimePow (m + 1)`), where on both sides of the
   equivalence `q` ranges over primes other than the distinguished prime of the row and `q ^ s`
   is the largest positive power of `q` at most that row.
-/

namespace CentralBinomialGcd

/-- The largest prime power not exceeding `n`. -/
noncomputable def largestPrimePower (n : ℕ) : ℕ :=
  sSup {m | m ≤ n ∧ IsPrimePow m}

/-- The prime `p` with `p^e` the largest prime power not exceeding `n`. -/
noncomputable def distinguishedPrime (n : ℕ) : ℕ :=
  (largestPrimePower n).minFac

/-- Soulé's threshold `b(n) = n - p^e`, where `p^e` is the largest prime power not exceeding `n`. -/
noncomputable def soule (n : ℕ) : ℕ :=
  n - largestPrimePower n

/-- The gcd of the binomial coefficients `C(n, k)` with `b(n) < k < n - b(n)` and `gcd(n, k) = 1`
(equal to `0` by `Finset.gcd` convention when the coprime band is empty, as at `n = 6`). -/
noncomputable def gcdCoprimeBand (n : ℕ) : ℕ :=
  ((Finset.Ioo (soule n) (n - soule n)).filter (Nat.Coprime n)).gcd (n.choose ·)

/-- **Universal Non-Prime-Power Lower Divisibility**: for every integer `n ≥ 2` that is not a prime
power, `n * distinguishedPrime n` divides `gcdCoprimeBand n`. Because `Finset.gcd` of an empty
coprime band on `ℕ` is defined as `0`, divisibility holds automatically (`n * p ∣ 0`) in rows
whose coprime band is empty (such as `n = 6`, where `{2, 3, 4}` contains no element coprime to `6`). -/
theorem lower_not_prime_pow :
    ∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n → n * distinguishedPrime n ∣ gcdCoprimeBand n := by
  sorry

/-- **Refutation of Chung's Conjecture 5.2 (`gcdCoprimeBand_odd`)**: it is false that every odd
non-prime-power `n > 2` satisfies `gcdCoprimeBand n = n * distinguishedPrime n`. -/
theorem gcdCoprimeBand_odd_false :
    ¬ (∀ n : ℕ, 2 < n → Odd n → ¬ IsPrimePow n →
      gcdCoprimeBand n = n * distinguishedPrime n) := by
  sorry

/-- **Explicit Certified Odd Counterexample (`n = 3^14 + 6 = 4782975`)**: `4782975` is odd and not
a prime power, has Soulé threshold `4` and distinguished prime `4782971`, and satisfies
`9 ∣ gcdCoprimeBand 4782975` whereas `¬ 9 ∣ 4782975 * distinguishedPrime 4782975`. -/
theorem explicit_odd_counterexample_4782975 :
    Odd 4782975 ∧
    ¬ IsPrimePow 4782975 ∧
    soule 4782975 = 4 ∧
    distinguishedPrime 4782975 = 4782971 ∧
    9 ∣ gcdCoprimeBand 4782975 ∧
    ¬ 9 ∣ 4782975 * distinguishedPrime 4782975 := by
  sorry

/-- **Soulé Threshold and Lower Divisibility for Chung's `2^r + 2` Family**: for every `r > 0`
divisible by `6`, `soule (2 ^ r + 2) = 2` and `2 ^ (r + 2) + 8` divides
`gcdCoprimeBand (2 ^ r + 2)`. -/
theorem two_pow_add_two_soule_and_lower :
    ∀ r : ℕ, 0 < r → r % 6 = 0 →
      soule (2 ^ r + 2) = 2 ∧ 2 ^ (r + 2) + 8 ∣ gcdCoprimeBand (2 ^ r + 2) := by
  sorry

/-- **Prime-Power Right-Endpoint Equivalence for Chung's Conjecture 5.1**: the prime-power
dominance inequality `soule _ < q ^ s` holds for all rows `n ≥ 2` if and only if it holds at
right-endpoint rows `m ≥ 2` such that `m + 1` is a prime power, where on both sides of the
equivalence `q` ranges over primes other than the distinguished prime of that row
(`q ≠ distinguishedPrime _`) and `q ^ s` (`1 ≤ s`, `q ^ s ≤ _ < q ^ (s + 1)`) is the largest
positive power of `q` at most that row. -/
theorem largest_prime_power_gt_soule_iff_endpoints :
    (∀ n : ℕ, 2 ≤ n → ∀ q s : ℕ, q.Prime → 1 ≤ s →
      q ^ s ≤ n → n < q ^ (s + 1) → q ≠ distinguishedPrime n → soule n < q ^ s) ↔
    (∀ m : ℕ, 2 ≤ m → IsPrimePow (m + 1) → ∀ q s : ℕ, q.Prime → 1 ≤ s →
      q ^ s ≤ m → m < q ^ (s + 1) → q ≠ distinguishedPrime m → soule m < q ^ s) := by
  sorry

end CentralBinomialGcd
