module

public import CentralBinomialGcd.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CentralBinomialGcd

noncomputable def band (n : ℕ) : Finset ℕ :=
  (Finset.Ioo (soule n) (n - soule n)).filter
    (Nat.Coprime n)

theorem mem_band {n k : ℕ} :
    k ∈ band n ↔
      (soule n < k ∧ k < n - soule n) ∧ Nat.Coprime n k := by
  simp only [band, Finset.mem_filter, Finset.mem_Ioo]

theorem dvd_band_gcd {n d : ℕ}
    (h : ∀ k ∈ band n, d ∣ Nat.choose n k) :
    d ∣ gcdCoprimeBand n := by
  change d ∣ (band n).gcd (fun k => Nat.choose n k)
  apply Finset.dvd_gcd
  exact h

theorem band_gcd_dvd {n k : ℕ} (hk : k ∈ band n) :
    gcdCoprimeBand n ∣ Nat.choose n k := by
  change (band n).gcd (fun j => Nat.choose n j) ∣ Nat.choose n k
  apply Finset.gcd_dvd
  exact hk

/-! Natural-number characterization of prime powers. -/

private theorem nat_prime_pow_iff {n : ℕ} :
    IsPrimePow n ↔
      ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ p ^ e = n := by
  simp only [IsPrimePow, Nat.prime_iff]

/-! Elementary arithmetic helpers. -/

theorem cancel_dvd_left {a b c : ℕ}
    (ha : 0 < a) (h : a * b ∣ a * c) :
    b ∣ c := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left ha
  rw [ht, mul_assoc]

private theorem coprime_cancel {a b c : ℕ}
    (hc : Nat.Coprime a b) (h : a ∣ b * c) :
    a ∣ c := by
  apply hc.dvd_of_dvd_mul_left
  simpa only [mul_comm] using h

theorem prime_eq_of_prime_dvd {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q) :
    p = q := by
  rcases (Nat.dvd_prime hq).mp h with h1 | h2
  · exact (hp.ne_one h1).elim
  · exact h2

theorem prime_eq_of_dvd_prime_pow {p q e : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q ^ e) :
    p = q :=
  prime_eq_of_prime_dvd hp hq (hp.dvd_of_dvd_pow h)

theorem not_prime_pow_of_two_primes {n p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n) :
    ¬ IsPrimePow n := by
  intro hn
  obtain ⟨a, e, ha, _, he⟩ := nat_prime_pow_iff.mp hn
  rw [← he] at hpn hqn
  exact hne
    ((prime_eq_of_dvd_prime_pow hp ha hpn).trans
      (prime_eq_of_dvd_prime_pow hq ha hqn).symm)

theorem prime_pow_of_prime {p : ℕ} (hp : Nat.Prime p) :
    IsPrimePow p := by
  exact nat_prime_pow_iff.mpr
    ⟨p, 1, hp, by decide, pow_one p⟩

private theorem choose_step_succ (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) =
      (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      simp [Nat.choose_succ_succ]
  | succ n ih =>
    cases k with
    | zero =>
      simp
    | succ k =>
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      calc
        (k + 1 + 1) *
            (Nat.choose (n + 1) (k + 1) +
              Nat.choose (n + 1) (k + 1 + 1)) =
            (k + 1) * Nat.choose (n + 1) (k + 1) +
              (k + 1 + 1) * Nat.choose (n + 1) (k + 1 + 1) +
              Nat.choose (n + 1) (k + 1) := by ring
        _ = (n + 1) * Nat.choose n k +
              (n + 1) * Nat.choose n (k + 1) +
              Nat.choose (n + 1) (k + 1) := by
          rw [ih k, ih (k + 1)]
        _ = (n + 1 + 1) * Nat.choose (n + 1) (k + 1) := by
          rw [Nat.choose_succ_succ n k]
          ring

theorem choose_step {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    k * Nat.choose n k =
      n * Nat.choose (n - 1) (k - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      simpa only [Nat.succ_sub_one] using choose_step_succ n k

theorem self_dvd_choose_of_coprime {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hc : Nat.Coprime n k) :
    n ∣ Nat.choose n k := by
  apply coprime_cancel hc
  rw [choose_step hn hk]
  exact dvd_mul_right _ _

/-! Divisibility of binomial coefficients in a prime-power block. -/

theorem prime_dvd_choose_multiple {p e A j : ℕ}
    (hp : Nat.Prime p) (hA : 0 < A)
    (hm : p ^ e ∣ A) (hj : 0 < j) (hlt : j < p ^ e) :
    p ∣ Nat.choose A j := by
  by_contra h
  have hc : Nat.Coprime (p ^ e) (Nat.choose A j) :=
    (hp.coprime_iff_not_dvd.mpr h).pow_left e
  have hd : p ^ e ∣ j * Nat.choose A j := by
    rw [choose_step hA hj]
    exact dvd_mul_of_dvd_left hm _
  have hj' : p ^ e ∣ j := by
    apply coprime_cancel hc
    rw [mul_comm]
    exact hd
  exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hj hj')

theorem prime_dvd_choose_gap {p e A : ℕ}
    (hp : Nat.Prime p) (hA : 0 < A) (hm : p ^ e ∣ A)
    (d j : ℕ) (hd : d < j) (hj : j < p ^ e) :
    p ∣ Nat.choose (A + d) j := by
  induction d generalizing j with
  | zero =>
    rw [Nat.add_zero]
    exact prime_dvd_choose_multiple hp hA hm hd hj
  | succ d ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [← Nat.add_assoc, Nat.choose_succ_succ]
      exact dvd_add
        (ih j (by omega) (by omega))
        (ih (j + 1) (by omega) hj)

theorem prime_not_dvd_choose_prev {p e A : ℕ}
    (hp : Nat.Prime p) (hA : 0 < A) (hm : p ^ e ∣ A)
    (j : ℕ) (hj : j < p ^ e) :
    ¬ p ∣ Nat.choose (A - 1) j := by
  induction j with
  | zero =>
    rw [Nat.choose_zero_right]
    exact hp.not_dvd_one
  | succ j ih =>
    intro h
    have hrow : p ∣ Nat.choose A (j + 1) :=
      prime_dvd_choose_multiple hp hA hm (Nat.succ_pos j) hj
    have he : (A - 1).succ = A := Nat.sub_add_cancel hA
    have hsum :
        p ∣ Nat.choose (A - 1) j +
          Nat.choose (A - 1) (j + 1) := by
      rw [← Nat.choose_succ_succ, he]
      exact hrow
    have hsub := Nat.dvd_sub hsum h
    rw [Nat.add_sub_cancel] at hsub
    exact ih (by omega) hsub

/-! Upper-digit witness. -/

theorem prime_not_dvd_choose_top {p e n k : ℕ}
    (hp : Nat.Prime p) (hkn : k ≤ n)
    (hm : p ^ e ∣ k) (hn : n < p ^ (e + 1)) :
    ¬ p ∣ Nat.choose n k := by
  cases k with
  | zero =>
    rw [Nat.choose_zero_right]
    exact hp.not_dvd_one
  | succ k =>
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases heq : k + 1 = n + 1
      · rw [heq, Nat.choose_self]
        exact hp.not_dvd_one
      · intro h
        have hprod :
            p ^ (e + 1) ∣ (n + 1) * Nat.choose n k := by
          rw [← choose_step_succ n k, pow_succ]
          exact mul_dvd_mul hm h
        have hprev : p ∣ Nat.choose n k := by
          by_contra hu
          have hc : Nat.Coprime (p ^ (e + 1)) (Nat.choose n k) :=
            (hp.coprime_iff_not_dvd.mpr hu).pow_left (e + 1)
          have hd : p ^ (e + 1) ∣ n + 1 := by
            apply coprime_cancel hc
            rw [mul_comm]
            exact hprod
          exact (Nat.not_le_of_lt hn)
            (Nat.le_of_dvd (Nat.succ_pos n) hd)
        rw [Nat.choose_succ_succ] at h
        have hsub := Nat.dvd_sub h hprev
        rw [Nat.add_sub_cancel_left] at hsub
        exact ih (by omega) (by omega) hsub

/-! The maximum prime power. -/

theorem largest_le (n : ℕ) (hn : 2 ≤ n) :
    largestPrimePower n ≤ n := by
  unfold largestPrimePower
  apply csSup_le
  · exact ⟨2, hn, prime_pow_of_prime Nat.prime_two⟩
  · intro m hm
    exact hm.1

theorem le_largest {n m : ℕ}
    (hm : m ≤ n) (hp : IsPrimePow m) :
    m ≤ largestPrimePower n := by
  unfold largestPrimePower
  apply le_csSup
  · exact ⟨n, fun _ h => h.1⟩
  · exact ⟨hm, hp⟩

theorem two_le_largest {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ largestPrimePower n :=
  le_largest hn (prime_pow_of_prime Nat.prime_two)

theorem largest_is_prime_pow {n : ℕ} (hn : 2 ≤ n) :
    IsPrimePow (largestPrimePower n) := by
  by_contra h
  have hl := two_le_largest hn
  have hu : largestPrimePower n ≤ largestPrimePower n - 1 := by
    change sSup {m : ℕ | m ≤ n ∧ IsPrimePow m} ≤ _
    apply csSup_le
    · exact ⟨2, hn, prime_pow_of_prime Nat.prime_two⟩
    · intro m hm
      have hle : m ≤ largestPrimePower n :=
        le_largest hm.1 hm.2
      have hne : m ≠ largestPrimePower n := by
        intro he
        apply h
        rw [← he]
        exact hm.2
      omega
  omega

theorem largest_eq_of_certificate {n L : ℕ}
    (hL : L ≤ n) (hpp : IsPrimePow L)
    (hmax : ∀ m : ℕ, L < m → m ≤ n → ¬ IsPrimePow m) :
    largestPrimePower n = L := by
  apply Nat.le_antisymm
  · unfold largestPrimePower
    apply csSup_le
    · exact ⟨L, hL, hpp⟩
    · intro m hm
      by_contra h
      exact hmax m (by omega) hm.1 hm.2
  · exact le_largest hL hpp

theorem largest_base {n : ℕ} (hn : 2 ≤ n) :
    ∃ e : ℕ, 0 < e ∧
      Nat.Prime (distinguishedPrime n) ∧
      distinguishedPrime n ^ e = largestPrimePower n := by
  obtain ⟨p, e, hp, he, hpow⟩ :=
    nat_prime_pow_iff.mp (largest_is_prime_pow hn)
  have hl := two_le_largest hn
  have hprime : Nat.Prime (distinguishedPrime n) := by
    unfold distinguishedPrime
    exact Nat.minFac_prime (by omega)
  have hd : distinguishedPrime n ∣ p ^ e := by
    rw [hpow]
    exact Nat.minFac_dvd _
  have hb : distinguishedPrime n = p :=
    prime_eq_of_dvd_prime_pow hprime hp hd
  refine ⟨e, he, hprime, ?_⟩
  rw [hb, hpow]

theorem soule_pos_of_not_prime_pow {n : ℕ}
    (hn : 2 ≤ n) (hpp : ¬ IsPrimePow n) :
    0 < soule n := by
  have hl := largest_le n hn
  have hne : largestPrimePower n ≠ n := by
    intro he
    have h := largest_is_prime_pow hn
    rw [he] at h
    exact hpp h
  unfold soule
  omega

/-! General lower bound. -/

theorem prime_not_dvd_of_coprime {p n k : ℕ}
    (hp : Nat.Prime p) (hpn : p ∣ n) (hc : Nat.Coprime n k) :
    ¬ p ∣ k := by
  intro hpk
  have h := Nat.dvd_gcd hpn hpk
  change Nat.gcd n k = 1 at hc
  rw [hc] at h
  exact hp.not_dvd_one h

private theorem normalized_choose_identity {n k d : ℕ}
    (hn : 0 < n) (hk : 0 < k)
    (hd : Nat.choose n k = n * d) :
    k * d = Nat.choose (n - 1) (k - 1) := by
  apply Nat.eq_of_mul_eq_mul_left hn
  calc
    n * (k * d) = k * (n * d) := by ring
    _ = k * Nat.choose n k := by rw [hd]
    _ = n * Nat.choose (n - 1) (k - 1) :=
      choose_step hn hk

theorem lower_at_index {n p e s k : ℕ}
    (hp : Nat.Prime p) (hn : n = p ^ e + s)
    (hs : 0 < s) (hsk : s < k) (hk : k < p ^ e)
    (hc : Nat.Coprime n k) :
    n * p ∣ Nat.choose n k := by
  have hpow : 0 < p ^ e := pow_pos hp.pos e
  have hnp : 0 < n := by omega
  have hkp : 0 < k := by omega
  have hd : n ∣ Nat.choose n k :=
    self_dvd_choose_of_coprime hnp hkp hc
  by_cases hpn : p ∣ n
  · have hpk : ¬ p ∣ k :=
      prime_not_dvd_of_coprime hp hpn hc
    have hprev : p ∣ Nat.choose (n - 1) (k - 1) := by
      rw [show n - 1 = p ^ e + (s - 1) by omega]
      exact prime_dvd_choose_gap
        (p := p) (e := e) (A := p ^ e)
        hp hpow (dvd_refl _)
        (s - 1) (k - 1) (by omega)
        (lt_of_le_of_lt (Nat.sub_le k 1) hk)
    obtain ⟨a, ha⟩ := hd
    have heq := normalized_choose_identity hnp hkp ha
    rw [← heq] at hprev
    have hpa : p ∣ a :=
      (hp.dvd_mul.mp hprev).resolve_left hpk
    rw [ha]
    exact mul_dvd_mul (dvd_refl n) hpa
  · have hpc : Nat.Coprime n p :=
      (hp.coprime_iff_not_dvd.mpr hpn).symm
    have hchoose : p ∣ Nat.choose n k := by
      rw [hn]
      exact prime_dvd_choose_gap
        (p := p) (e := e) (A := p ^ e)
        hp hpow (dvd_refl _) s k hsk hk
    exact hpc.mul_dvd_of_dvd_of_dvd hd hchoose

theorem lower_soule_pos (n : ℕ)
    (hn : 2 ≤ n) (hs : 0 < soule n) :
    n * distinguishedPrime n ∣ gcdCoprimeBand n := by
  obtain ⟨e, _, hp, he⟩ := largest_base hn
  have hl := largest_le n hn
  have hn' : n = distinguishedPrime n ^ e + soule n := by
    rw [he]
    unfold soule
    omega
  apply dvd_band_gcd
  intro k hk
  obtain ⟨⟨hsk, hku⟩, hc⟩ := mem_band.mp hk
  have hbound : k < distinguishedPrime n ^ e := by
    rw [he]
    unfold soule at hku
    omega
  exact lower_at_index hp hn' hs hsk hbound hc

theorem lower_not_prime_pow_proof (n : ℕ)
    (hn : 2 ≤ n) (hpp : ¬ IsPrimePow n) :
    n * distinguishedPrime n ∣ gcdCoprimeBand n :=
  lower_soule_pos n hn (soule_pos_of_not_prime_pow hn hpp)

/-! Formal counterexample to gcdCoprimeBand_odd. -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem prime_4782971 : Nat.Prime 4782971 := by
  norm_num

theorem not_pp_4782972 : ¬ IsPrimePow 4782972 := by
  exact not_prime_pow_of_two_primes
    (n := 4782972) (p := 2) (q := 3)
    Nat.prime_two Nat.prime_three
    (by decide) (by decide) (by decide)

theorem not_pp_4782973 : ¬ IsPrimePow 4782973 := by
  exact not_prime_pow_of_two_primes
    (n := 4782973) (p := 13) (q := 97)
    (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)

theorem not_pp_4782974 : ¬ IsPrimePow 4782974 := by
  exact not_prime_pow_of_two_primes
    (n := 4782974) (p := 2) (q := 7)
    Nat.prime_two (by norm_num)
    (by decide) (by decide) (by decide)

theorem not_pp_4782975 : ¬ IsPrimePow 4782975 := by
  exact not_prime_pow_of_two_primes
    (n := 4782975) (p := 3) (q := 5)
    Nat.prime_three (by norm_num)
    (by decide) (by decide) (by decide)

theorem largest_4782975 :
    largestPrimePower 4782975 = 4782971 := by
  refine largest_eq_of_certificate
    (n := 4782975) (L := 4782971)
    (by decide) (prime_pow_of_prime prime_4782971) ?_
  intro m hm hu
  have hcases :
      m = 4782972 ∨ m = 4782973 ∨
      m = 4782974 ∨ m = 4782975 := by omega
  rcases hcases with h | h | h | h
  · rw [h]
    exact not_pp_4782972
  · rw [h]
    exact not_pp_4782973
  · rw [h]
    exact not_pp_4782974
  · rw [h]
    exact not_pp_4782975

theorem distinguished_4782975 :
    distinguishedPrime 4782975 = 4782971 := by
  unfold distinguishedPrime
  rw [largest_4782975]
  exact prime_4782971.minFac_eq

theorem soule_4782975 : soule 4782975 = 4 := by
  norm_num [soule, largest_4782975]

theorem counterexample_index_bounds {k : ℕ}
    (hk : k ∈ band 4782975) :
    7 ≤ k ∧ k < 3 ^ 14 := by
  obtain ⟨⟨ha, hb⟩, hc⟩ := mem_band.mp hk
  rw [soule_4782975] at ha hb
  have h3 : ¬ 3 ∣ k :=
    prime_not_dvd_of_coprime Nat.prime_three
      (by decide : 3 ∣ 4782975) hc
  have h5 : ¬ 5 ∣ k :=
    prime_not_dvd_of_coprime (by norm_num : Nat.Prime 5)
      (by decide : 5 ∣ 4782975) hc
  have hne5 : k ≠ 5 := by
    intro h
    subst k
    exact h5 (dvd_refl 5)
  have hne6 : k ≠ 6 := by
    intro h
    subst k
    exact h3 (by decide)
  have hne9 : k ≠ 4782969 := by
    intro h
    subst k
    exact h3 (by decide)
  have hne0 : k ≠ 4782970 := by
    intro h
    subst k
    exact h5 (by decide)
  change 7 ≤ k ∧ k < 4782969
  omega

theorem counterexample_prev_choose {k : ℕ}
    (hk : k ∈ band 4782975) :
    3 ∣ Nat.choose (4782975 - 1) (k - 1) := by
  obtain ⟨ha, hb⟩ := counterexample_index_bounds hk
  rw [show (4782975 : ℕ) - 1 = 3 ^ 14 + 5 by norm_num]
  exact prime_dvd_choose_gap
    (p := 3) (e := 14) (A := 3 ^ 14)
    Nat.prime_three (by positivity) (dvd_refl _)
    5 (k - 1) (by omega)
    (lt_of_le_of_lt (Nat.sub_le k 1) hb)

private theorem nine_dvd_choose_of_prev {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k)
    (h3 : 3 ∣ n) (hc : Nat.Coprime n k)
    (hprev : 3 ∣ Nat.choose (n - 1) (k - 1)) :
    9 ∣ Nat.choose n k := by
  have h3k : ¬ 3 ∣ k :=
    prime_not_dvd_of_coprime Nat.prime_three h3 hc
  have hcop : Nat.Coprime 9 k := by
    change Nat.Coprime (3 ^ 2) k
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3k).pow_left 2
  apply coprime_cancel hcop
  rw [choose_step hn hk]
  change 3 * 3 ∣ n * Nat.choose (n - 1) (k - 1)
  exact mul_dvd_mul h3 hprev

theorem nine_dvd_counterexample_choose {k : ℕ}
    (hk : k ∈ band 4782975) :
    9 ∣ Nat.choose 4782975 k := by
  have hc := (mem_band.mp hk).2
  have hkp := (counterexample_index_bounds hk).1
  exact nine_dvd_choose_of_prev
    (n := 4782975) (k := k)
    (by decide) (by omega)
    (by decide) hc (counterexample_prev_choose hk)

theorem nine_dvd_counterexample_gcd :
    9 ∣ gcdCoprimeBand 4782975 := by
  apply dvd_band_gcd
  intro k hk
  exact nine_dvd_counterexample_choose hk

theorem nine_not_dvd_counterexample_target :
    ¬ 9 ∣ 4782975 * distinguishedPrime 4782975 := by
  rw [distinguished_4782975]
  decide

theorem gcdCoprimeBand_counterexample :
    gcdCoprimeBand 4782975 ≠
      4782975 * distinguishedPrime 4782975 := by
  intro h
  apply nine_not_dvd_counterexample_target
  rw [← h]
  exact nine_dvd_counterexample_gcd

theorem not_gcdCoprimeBand_odd :
    ¬ (∀ n : ℕ, 2 < n → Odd n → ¬ IsPrimePow n →
      gcdCoprimeBand n = n * distinguishedPrime n) := by
  intro h
  apply gcdCoprimeBand_counterexample
  exact h 4782975 (by decide)
    ⟨2391487, by norm_num⟩ not_pp_4782975

/-! The case s = 0. -/

theorem largest_three : largestPrimePower 3 = 3 := by
  exact Nat.le_antisymm
    (largest_le 3 (by decide))
    (le_largest (le_refl 3) (prime_pow_of_prime Nat.prime_three))

theorem gcd_three : gcdCoprimeBand 3 = 3 := by
  have hs : soule 3 = 0 := by
    simp [soule, largest_three]
  apply Nat.dvd_antisymm
  · have hk : 1 ∈ band 3 := by
      rw [mem_band, hs]
      decide
    simpa using band_gcd_dvd hk
  · apply dvd_band_gcd
    intro k hk
    obtain ⟨⟨ha, _⟩, hc⟩ := mem_band.mp hk
    rw [hs] at ha
    exact self_dvd_choose_of_coprime (by decide) ha hc

theorem lower_bound_requires_positive_soule :
    ¬ 3 * distinguishedPrime 3 ∣ gcdCoprimeBand 3 := by
  unfold distinguishedPrime
  rw [largest_three, Nat.prime_three.minFac_eq, gcd_three]
  decide

/-! Arithmetic for the family N = 2^r + 2. -/

theorem two_pow_mod_nine {r : ℕ} (h6 : r % 6 = 0) :
    2 ^ r % 9 = 1 := by
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h6
  have h : Nat.ModEq 9 (2 ^ 6) 1 := by decide
  have hpow := h.pow t
  rw [← pow_mul, one_pow] at hpow
  rw [ht]
  exact hpow

private theorem two_pow_residue {r : ℕ} (h6 : r % 6 = 0) :
    ∃ t : ℕ, 2 ^ r = 1 + 9 * t := by
  refine ⟨2 ^ r / 9, ?_⟩
  have h := Nat.mod_add_div (2 ^ r) 9
  rw [two_pow_mod_nine h6] at h
  exact h.symm

theorem three_dvd_two_pow_add_two {r : ℕ}
    (h6 : r % 6 = 0) :
    3 ∣ 2 ^ r + 2 := by
  obtain ⟨t, ht⟩ := two_pow_residue h6
  refine ⟨1 + 3 * t, ?_⟩
  rw [ht]
  ring

theorem nine_not_dvd_two_pow_add_two {r : ℕ}
    (h6 : r % 6 = 0) :
    ¬ 9 ∣ 2 ^ r + 2 := by
  obtain ⟨t, ht⟩ := two_pow_residue h6
  rw [ht]
  rintro ⟨u, hu⟩
  omega

theorem two_dvd_two_pow_add_two {r : ℕ} (hr : 0 < r) :
    2 ∣ 2 ^ r + 2 := by
  exact dvd_add (dvd_pow_self 2 hr.ne') (dvd_refl _)

theorem not_pp_two_pow_add_two {r : ℕ}
    (hr : 0 < r) (h6 : r % 6 = 0) :
    ¬ IsPrimePow (2 ^ r + 2) := by
  exact not_prime_pow_of_two_primes
    (n := 2 ^ r + 2) (p := 2) (q := 3)
    Nat.prime_two Nat.prime_three (by decide)
    (two_dvd_two_pow_add_two hr)
    (three_dvd_two_pow_add_two h6)

/-! Prime bases of nontrivial factors. -/

theorem prime_base_dvd_factor {p e a b : ℕ}
    (hp : Nat.Prime p) (ha : 1 < a)
    (he : a * b = p ^ e) :
    p ∣ a := by
  obtain ⟨q, hq, hqa⟩ :=
    Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  have hd : q ∣ p ^ e := by
    rw [← he]
    exact dvd_mul_of_dvd_left hqa _
  have heq := prime_eq_of_dvd_prime_pow hq hp hd
  rw [← heq]
  exact hqa

theorem cube_add_one_not_prime_pow {x : ℕ}
    (hx : 2 ≤ x) (h3 : ¬ 3 ∣ x ^ 3 + 1) :
    ¬ IsPrimePow (x ^ 3 + 1) := by
  obtain ⟨z, hz⟩ : ∃ z : ℕ, x = z + 2 :=
    ⟨x - 2, by omega⟩
  subst x
  intro hpp
  obtain ⟨p, e, hp, _, he⟩ := nat_prime_pow_iff.mp hpp
  have hfac :
      (z + 3) * ((z + 3) * z + 3) = p ^ e := by
    rw [he]
    ring
  have hfac' :
      ((z + 3) * z + 3) * (z + 3) = p ^ e := by
    rw [mul_comm]
    exact hfac
  have ha : p ∣ z + 3 :=
    prime_base_dvd_factor
      (a := z + 3) (b := (z + 3) * z + 3)
      hp (by omega) hfac
  have hb : p ∣ (z + 3) * z + 3 :=
    prime_base_dvd_factor
      (a := (z + 3) * z + 3) (b := z + 3)
      hp (by omega) hfac'
  have hc : p ∣ (z + 3) * z :=
    dvd_mul_of_dvd_left ha _
  have hd := Nat.dvd_sub hb hc
  rw [Nat.add_sub_cancel_left] at hd
  have hp3 := prime_eq_of_prime_dvd hp Nat.prime_three hd
  subst p
  apply h3
  rw [show (z + 2) ^ 3 + 1 =
    (z + 3) * ((z + 3) * z + 3) by ring]
  exact dvd_mul_of_dvd_left ha _

theorem not_pp_two_pow_add_one {r : ℕ}
    (hr : 0 < r) (h6 : r % 6 = 0) :
    ¬ IsPrimePow (2 ^ r + 1) := by
  have h3 : ¬ 3 ∣ 2 ^ r + 1 := by
    obtain ⟨u, hu⟩ := two_pow_residue h6
    rw [hu]
    rintro ⟨v, hv⟩
    omega
  have hd : 3 ∣ r :=
    dvd_trans (by decide : 3 ∣ 6)
      (Nat.dvd_of_mod_eq_zero h6)
  obtain ⟨t, ht⟩ := hd
  have htpos : 0 < t := by omega
  have hx : 2 ≤ 2 ^ t := by
    exact Nat.le_of_dvd (by positivity)
      (dvd_pow_self 2 htpos.ne')
  have he : 2 ^ r = (2 ^ t) ^ 3 := by
    rw [← pow_mul, ht, Nat.mul_comm t 3]
  rw [he] at h3 ⊢
  exact cube_add_one_not_prime_pow hx h3

theorem largest_two_pow_add_two (r : ℕ)
    (hr : 0 < r) (h6 : r % 6 = 0) :
    largestPrimePower (2 ^ r + 2) = 2 ^ r := by
  apply largest_eq_of_certificate
  · exact Nat.le_add_right _ _
  · exact nat_prime_pow_iff.mpr
      ⟨2, r, Nat.prime_two, hr, rfl⟩
  · intro m hm hu
    have hcases : m = 2 ^ r + 1 ∨ m = 2 ^ r + 2 := by
      omega
    rcases hcases with h | h
    · rw [h]
      exact not_pp_two_pow_add_one hr h6
    · rw [h]
      exact not_pp_two_pow_add_two hr h6

theorem soule_two_pow_add_two (r : ℕ)
    (hr : 0 < r) (h6 : r % 6 = 0) :
    soule (2 ^ r + 2) = 2 := by
  unfold soule
  rw [largest_two_pow_add_two r hr h6]
  exact Nat.add_sub_cancel_left (2 ^ r) 2

theorem target_two_pow_add_two (r : ℕ) :
    2 ^ (r + 2) + 8 = 4 * (2 ^ r + 2) := by
  rw [pow_add]
  ring

/-! The two-adic divisibility computation. -/

theorem two_divides_of_pow_dvd_mul {e a b : ℕ}
    (h : 2 ^ e ∣ a * b) (ha : ¬ 2 ^ e ∣ a) :
    2 ∣ b := by
  by_contra hb
  have hc : Nat.Coprime (2 ^ e) b :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hb).pow_left e
  apply ha
  apply coprime_cancel hc
  rw [mul_comm]
  exact h

theorem four_dvd_of_missing_top_power {a b t : ℕ}
    (h : 2 ^ (t + 2) ∣ a * b)
    (ha : ¬ 2 ^ (t + 1) ∣ a) :
    4 ∣ b := by
  have ha' : ¬ 2 ^ (t + 2) ∣ a := by
    intro hd
    apply ha
    exact dvd_trans
      (pow_dvd_pow 2 (by omega : t + 1 ≤ t + 2)) hd
  have hb := two_divides_of_pow_dvd_mul h ha'
  obtain ⟨c, hc⟩ := hb
  have hm : 2 ^ (t + 1) ∣ a * c := by
    apply cancel_dvd_left (a := 2) (by decide)
    calc
      2 * 2 ^ (t + 1) = 2 ^ (t + 2) := by
        rw [mul_comm]
        exact (pow_succ 2 (t + 1)).symm
      _ ∣ a * b := h
      _ = 2 * (a * c) := by
        rw [hc]
        ring
  have hc' := two_divides_of_pow_dvd_mul hm ha
  obtain ⟨u, hu⟩ := hc'
  refine ⟨u, ?_⟩
  rw [hc, hu]
  ring

theorem normalized_two_power {r k d : ℕ}
    (_hr : 0 < r) (hk : 2 < k)
    (hd : Nat.choose (2 ^ r + 2) k = (2 ^ r + 2) * d) :
    2 ^ r ∣ (k - 1) * (k * (k - 2) * d) := by
  have hn : 0 < (2 : ℕ) ^ r + 2 :=
    Nat.succ_pos _
  have hk0 : 0 < k := by omega
  have hk1 : 0 < k - 1 := by omega
  have hk2 : 0 < k - 2 := by omega
  have hpow : 0 < (2 : ℕ) ^ r :=
    pow_pos (by decide) r
  have h1 :
      k * d = Nat.choose (2 ^ r + 1) (k - 1) := by
    have h := normalized_choose_identity
      (n := 2 ^ r + 2) (k := k) (d := d) hn hk0 hd
    simpa only [Nat.succ_sub_one] using h
  have h2 :
      (k - 1) * (k * d) =
        (2 ^ r + 1) * Nat.choose (2 ^ r) (k - 2) := by
    have h := choose_step
      (n := 2 ^ r + 1) (k := k - 1)
      (Nat.succ_pos _) hk1
    rw [← h1, Nat.add_sub_cancel, Nat.sub_sub] at h
    exact h
  have h3 :
      (k - 2) * Nat.choose (2 ^ r) (k - 2) =
        2 ^ r * Nat.choose (2 ^ r - 1) (k - 2 - 1) :=
    choose_step (n := 2 ^ r) (k := k - 2) hpow hk2
  have heq :
      (k - 1) * (k * (k - 2) * d) =
        (2 ^ r + 1) *
          (2 ^ r * Nat.choose (2 ^ r - 1) (k - 2 - 1)) := by
    calc
      (k - 1) * (k * (k - 2) * d) =
          (k - 2) * ((k - 1) * (k * d)) := by ring
      _ = (k - 2) *
          ((2 ^ r + 1) * Nat.choose (2 ^ r) (k - 2)) := by
        rw [h2]
      _ = (2 ^ r + 1) *
          ((k - 2) * Nat.choose (2 ^ r) (k - 2)) := by ring
      _ = (2 ^ r + 1) *
          (2 ^ r * Nat.choose (2 ^ r - 1) (k - 2 - 1)) := by
        rw [h3]
  rw [heq]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem lower_two_pow_at_index {t k : ℕ}
    (hk : 2 < k) (hu : k < 2 ^ (t + 2))
    (hc : Nat.Coprime (2 ^ (t + 2) + 2) k) :
    4 * (2 ^ (t + 2) + 2) ∣
      Nat.choose (2 ^ (t + 2) + 2) k := by
  let N : ℕ := 2 ^ (t + 2) + 2
  have hn : 0 < N := by
    unfold N
    exact Nat.succ_pos _
  have hdvd : N ∣ Nat.choose N k :=
    self_dvd_choose_of_coprime hn (by omega) hc
  obtain ⟨d, hd⟩ := hdvd
  have h2k : ¬ 2 ∣ k :=
    prime_not_dvd_of_coprime Nat.prime_two
      (two_dvd_two_pow_add_two (by omega : 0 < t + 2)) hc
  have h2km : ¬ 2 ∣ k - 2 := by
    rintro ⟨u, hu'⟩
    apply h2k
    refine ⟨u + 1, ?_⟩
    omega
  have hm : ¬ 2 ^ (t + 1) ∣ k - 1 := by
    intro h
    have he : 2 ^ (t + 2) = 2 ^ (t + 1) * 2 :=
      pow_succ 2 (t + 1)
    obtain ⟨u, hu'⟩ := h
    have hu0 : u ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hu'
      omega
    have hu2 : u < 2 := by
      by_contra hge
      have hle : 2 ^ (t + 2) ≤ k - 1 := by
        rw [he, hu']
        exact Nat.mul_le_mul_left _ (by omega : 2 ≤ u)
      exact (Nat.not_le_of_lt hu)
        (le_trans hle (Nat.sub_le k 1))
    have hu1 : u = 1 := by omega
    rw [hu1, mul_one] at hu'
    have hkn : k ∣ 2 ^ (t + 2) + 2 := by
      refine ⟨2, ?_⟩
      rw [he, ← hu']
      omega
    have hg := Nat.dvd_gcd hkn (dvd_refl k)
    change Nat.gcd (2 ^ (t + 2) + 2) k = 1 at hc
    rw [hc] at hg
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hg
    omega
  have hv :
      2 ^ (t + 2) ∣ (k - 1) * (k * (k - 2) * d) :=
    normalized_two_power
      (r := t + 2) (k := k) (d := d)
      (by omega) hk hd
  have h4 : 4 ∣ k * (k - 2) * d :=
    four_dvd_of_missing_top_power (t := t) hv hm
  have hcop : Nat.Coprime 4 (k * (k - 2)) := by
    have hodd : ¬ 2 ∣ k * (k - 2) := by
      intro h
      exact (Nat.prime_two.dvd_mul.mp h).elim h2k h2km
    change Nat.Coprime (2 ^ 2) (k * (k - 2))
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left 2
  have h4d : 4 ∣ d := coprime_cancel hcop h4
  change 4 * N ∣ Nat.choose N k
  rw [hd, mul_comm 4 N]
  exact mul_dvd_mul (dvd_refl N) h4d

theorem lower_two_pow_add_two (r : ℕ)
    (hr : 0 < r) (h6 : r % 6 = 0) :
    4 * (2 ^ r + 2) ∣ gcdCoprimeBand (2 ^ r + 2) := by
  have hr2 : 2 ≤ r := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, r = t + 2 :=
    ⟨r - 2, by omega⟩
  subst r
  apply dvd_band_gcd
  intro k hk
  obtain ⟨⟨ha, hb⟩, hc⟩ := mem_band.mp hk
  rw [soule_two_pow_add_two (t + 2) hr h6] at ha hb
  rw [Nat.add_sub_cancel] at hb
  exact lower_two_pow_at_index
    (t := t) (k := k) ha hb hc

/-! The remaining 3-adic condition. -/

def L3 (r : ℕ) : Prop :=
  ∃ k : ℕ,
    2 < k ∧
    k < 2 ^ r ∧
    Nat.Coprime (2 ^ r + 2) k ∧
    ¬ 3 ∣ Nat.choose (2 ^ r + 1) (k - 1)

theorem L3_of_target (r : ℕ)
    (hr : 0 < r) (h6 : r % 6 = 0)
    (hG : gcdCoprimeBand (2 ^ r + 2) = 2 ^ (r + 2) + 8) :
    L3 r := by
  by_contra hL
  have h9 : 9 ∣ gcdCoprimeBand (2 ^ r + 2) := by
    apply dvd_band_gcd
    intro k hk
    obtain ⟨⟨ha, hb⟩, hc⟩ := mem_band.mp hk
    rw [soule_two_pow_add_two r hr h6] at ha hb
    rw [Nat.add_sub_cancel] at hb
    have hprev : 3 ∣ Nat.choose (2 ^ r + 1) (k - 1) := by
      by_contra h
      exact hL ⟨k, ha, hb, hc, h⟩
    have h3 := three_dvd_two_pow_add_two h6
    apply nine_dvd_choose_of_prev
      (n := 2 ^ r + 2) (k := k)
      (Nat.succ_pos _) (by omega) h3 hc
    simpa only [Nat.succ_sub_one] using hprev
  rw [hG, target_two_pow_add_two] at h9
  have hc : Nat.Coprime 9 4 := by decide
  exact nine_not_dvd_two_pow_add_two h6
    (coprime_cancel hc h9)

theorem L3_excludes_extra_three (r : ℕ)
    (hr : 0 < r) (h6 : r % 6 = 0)
    (hL : L3 r) :
    ¬ (2 ^ r + 2) * 3 ∣ gcdCoprimeBand (2 ^ r + 2) := by
  obtain ⟨k, ha, hb, hc, hprev⟩ := hL
  intro h
  have hk : k ∈ band (2 ^ r + 2) := by
    rw [mem_band, soule_two_pow_add_two r hr h6,
      Nat.add_sub_cancel]
    exact ⟨⟨ha, hb⟩, hc⟩
  have hd := dvd_trans h (band_gcd_dvd hk)
  have hn : 0 < (2 : ℕ) ^ r + 2 := Nat.succ_pos _
  have hm : (2 ^ r + 2) * 3 ∣
      (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
    have he :
        k * Nat.choose (2 ^ r + 2) k =
          (2 ^ r + 2) * Nat.choose (2 ^ r + 1) (k - 1) := by
      simpa only [Nat.succ_sub_one] using
        choose_step (n := 2 ^ r + 2) (k := k)
          hn (by omega)
    rw [← he]
    exact dvd_mul_of_dvd_right hd _
  exact hprev (cancel_dvd_left hn hm)

/-! Endpoint reduction for the third conjecture. -/

def GapAt (n : ℕ) : Prop :=
  ∀ q s : ℕ, Nat.Prime q → 1 ≤ s →
    q ^ s ≤ n → n < q ^ (s + 1) →
    q ≠ distinguishedPrime n →
    soule n < q ^ s

theorem largest_constant_on_gap {n m : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ m)
    (hgap : ∀ a : ℕ, n < a → a ≤ m → ¬ IsPrimePow a) :
    largestPrimePower m = largestPrimePower n := by
  have hm : 2 ≤ m := le_trans hn hnm
  have hp := largest_is_prime_pow hm
  have hu := largest_le m hm
  have hl : largestPrimePower m ≤ n := by
    by_contra h
    exact hgap (largestPrimePower m) (by omega) hu hp
  apply Nat.le_antisymm
  · exact le_largest hl hp
  · exact le_largest
      (le_trans (largest_le n hn) hnm)
      (largest_is_prime_pow hn)

theorem gap_at_of_right_endpoint {n m : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ m)
    (hgap : ∀ a : ℕ, n < a → a ≤ m → ¬ IsPrimePow a)
    (hm : GapAt m) :
    GapAt n := by
  intro q s hq hs hlow hhigh hne
  have hL := largest_constant_on_gap hn hnm hgap
  have hnext : IsPrimePow (q ^ (s + 1)) :=
    nat_prime_pow_iff.mpr
      ⟨q, s + 1, hq, Nat.succ_pos s, rfl⟩
  have hupper : m < q ^ (s + 1) := by
    by_contra h
    exact hgap (q ^ (s + 1)) hhigh
      (Nat.le_of_not_gt h) hnext
  have hbase : distinguishedPrime m = distinguishedPrime n := by
    unfold distinguishedPrime
    rw [hL]
  have hne' : q ≠ distinguishedPrime m := by
    rw [hbase]
    exact hne
  have hresult := hm q s hq hs (le_trans hlow hnm) hupper hne'
  unfold soule at hresult ⊢
  rw [hL] at hresult
  exact lt_of_le_of_lt
    (Nat.sub_le_sub_right hnm (largestPrimePower n)) hresult

private theorem lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

theorem gap_all_iff_endpoints :
    (∀ n : ℕ, 2 ≤ n → GapAt n) ↔
    (∀ m : ℕ, 2 ≤ m → IsPrimePow (m + 1) → GapAt m) := by
  constructor
  · intro h m hm _
    exact h m hm
  · intro h n hn
    classical
    have hex : ∃ a : ℕ, n < a ∧ IsPrimePow a := by
      refine ⟨2 ^ n, lt_two_pow n, ?_⟩
      exact nat_prime_pow_iff.mpr
        ⟨2, n, Nat.prime_two, by omega, rfl⟩
    let B : ℕ := Nat.find hex
    have hB : n < B ∧ IsPrimePow B := Nat.find_spec hex
    let m : ℕ := B - 1
    have hnm : n ≤ m := by
      unfold m
      omega
    have hm : 2 ≤ m := le_trans hn hnm
    have he : m + 1 = B := by
      unfold m
      omega
    have hgap : ∀ a : ℕ, n < a → a ≤ m → ¬ IsPrimePow a := by
      intro a ha hu hp
      have hmin : B ≤ a := Nat.find_min' hex ⟨ha, hp⟩
      omega
    apply gap_at_of_right_endpoint hn hnm hgap
    apply h m hm
    rw [he]
    exact hB.2

theorem explicit_odd_counterexample_4782975_proof :
    Odd 4782975 ∧
    ¬ IsPrimePow 4782975 ∧
    soule 4782975 = 4 ∧
    distinguishedPrime 4782975 = 4782971 ∧
    9 ∣ gcdCoprimeBand 4782975 ∧
    ¬ 9 ∣ 4782975 * distinguishedPrime 4782975 := by
  refine ⟨⟨2391487, by norm_num⟩, not_pp_4782975, soule_4782975, distinguished_4782975,
    nine_dvd_counterexample_gcd, nine_not_dvd_counterexample_target⟩

theorem two_pow_add_two_soule_and_lower_proof (r : ℕ) (hr : 0 < r) (h6 : r % 6 = 0) :
    soule (2 ^ r + 2) = 2 ∧ 2 ^ (r + 2) + 8 ∣ gcdCoprimeBand (2 ^ r + 2) := by
  refine ⟨soule_two_pow_add_two r hr h6, ?_⟩
  rw [target_two_pow_add_two r]
  exact lower_two_pow_add_two r hr h6

theorem largest_prime_power_gt_soule_iff_endpoints_proof :
    (∀ n : ℕ, 2 ≤ n → ∀ q s : ℕ, q.Prime → 1 ≤ s →
      q ^ s ≤ n → n < q ^ (s + 1) → q ≠ distinguishedPrime n → soule n < q ^ s) ↔
    (∀ m : ℕ, 2 ≤ m → IsPrimePow (m + 1) → ∀ q s : ℕ, q.Prime → 1 ≤ s →
      q ^ s ≤ m → m < q ^ (s + 1) → q ≠ distinguishedPrime m → soule m < q ^ s) :=
  gap_all_iff_endpoints

end CentralBinomialGcd
