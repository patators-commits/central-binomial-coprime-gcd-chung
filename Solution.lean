module

public import CentralBinomialGcd

@[expose] public section

/-!
# Proved Solution Surface

Exports complete machine-checked proofs for every theorem declared in `Challenge.lean`.
-/

namespace CentralBinomialGcd

theorem lower_not_prime_pow :
    ∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n → n * distinguishedPrime n ∣ gcdCoprimeBand n :=
  lower_not_prime_pow_proof

theorem gcdCoprimeBand_odd_false :
    ¬ (∀ n : ℕ, 2 < n → Odd n → ¬ IsPrimePow n →
      gcdCoprimeBand n = n * distinguishedPrime n) :=
  not_gcdCoprimeBand_odd

theorem explicit_odd_counterexample_4782975 :
    Odd 4782975 ∧
    ¬ IsPrimePow 4782975 ∧
    soule 4782975 = 4 ∧
    distinguishedPrime 4782975 = 4782971 ∧
    9 ∣ gcdCoprimeBand 4782975 ∧
    ¬ 9 ∣ 4782975 * distinguishedPrime 4782975 :=
  explicit_odd_counterexample_4782975_proof

theorem two_pow_add_two_soule_and_lower :
    ∀ r : ℕ, 0 < r → r % 6 = 0 →
      soule (2 ^ r + 2) = 2 ∧ 2 ^ (r + 2) + 8 ∣ gcdCoprimeBand (2 ^ r + 2) :=
  two_pow_add_two_soule_and_lower_proof

theorem largest_prime_power_gt_soule_iff_endpoints :
    (∀ n : ℕ, 2 ≤ n → ∀ q s : ℕ, q.Prime → 1 ≤ s →
      q ^ s ≤ n → n < q ^ (s + 1) → q ≠ distinguishedPrime n → soule n < q ^ s) ↔
    (∀ m : ℕ, 2 ≤ m → IsPrimePow (m + 1) → ∀ q s : ℕ, q.Prime → 1 ≤ s →
      q ^ s ≤ m → m < q ^ (s + 1) → q ≠ distinguishedPrime m → soule m < q ^ s) :=
  largest_prime_power_gt_soule_iff_endpoints_proof

end CentralBinomialGcd
