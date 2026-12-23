import Canon.Lemmas.EichlerIntegral.BrieskornGauss.TrefoilSum
import Canon.Published3.ColouredJones.TrefoilSum

/-!
# The cyclotomic formula for the trefoil at a root of unity

The proofs use, for a root of unity `a` of order `4 r` and every integer colour `N`, the sum of the
first `r` terms of the cyclotomic series of the trefoil at `q = a ^ 4`. It is the official finite
sum for every positive colour that is congruent to `N` modulo `r`.

## Main result

* `trefoilSum_eq_leftTrefoilSum`.
-/

open Finset

namespace Published3.Links.TrefoilSum

variable {K : Type*} [Field K] {a : K} {r : ℕ}

/-- **The cyclotomic sum of the trefoil.** At a root of unity `q = a ^ 4` of order `r` the sum of
the proofs for the colour `N` is the official one for each positive colour congruent to `N` modulo
`r`, in particular for the colour `N` itself if `N` is positive. -/
theorem trefoilSum_eq_leftTrefoilSum (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) (q : Kˣ)
    (hq : (q : K) = a ^ 4) {N : ℤ} {n : ℕ} (hn : 1 ≤ n) (hN : (r : ℤ) ∣ N - n) :
    EichlerIntegral.trefoilSum a r N = leftTrefoilSum q n := by
  have h0 : a ≠ 0 := ha.ne_zero (by omega)
  have hqz (k : ℤ) : ((q ^ k : Kˣ) : K) = a ^ (4 * k) := by
    rw [Units.val_zpow_eq_zpow_val, hq, zpow_mul]
    norm_cast
  have hqn (k : ℕ) : (q : K) ^ k = a ^ (4 * (k : ℤ)) := by
    rw [← hqz, zpow_natCast, Units.val_pow_eq_pow_val]
  obtain ⟨c, hc⟩ := hN
  -- the factors of the two sums
  have h1 (m : ℕ) : Ring.qPochhammer ((q ^ (n + 1) : Kˣ) : K) q m =
      ∏ i ∈ range m, (1 - a ^ (4 * ((i : ℤ) + 1 + N))) := by
    refine prod_congr rfl fun i _ => congrArg _ ?_
    rw [Units.val_pow_eq_pow_val, ← pow_add, hqn]
    exact EichlerIntegral.zpow_eq_of_dvd_sub ha (by omega)
      ⟨-c, by push_cast; linear_combination -4 * hc⟩
  have h2 (m : ℕ) : Ring.qPochhammer ((q ^ (1 - n : ℤ) : Kˣ) : K) q m =
      ∏ i ∈ range m, (1 - a ^ (4 * ((i : ℤ) + 1 - N))) := by
    refine prod_congr rfl fun i _ => congrArg _ ?_
    rw [hqz, hqn, ← zpow_add₀ h0]
    exact EichlerIntegral.zpow_eq_of_dvd_sub ha (by omega)
      ⟨c, by push_cast; linear_combination 4 * hc⟩
  have h3 (m : ℕ) : (q : K) ^ m * Ring.qPochhammer ((q ^ (n + 1) : Kˣ) : K) q m *
      Ring.qPochhammer ((q ^ (1 - n : ℤ) : Kˣ) : K) q m = a ^ (4 * (m : ℤ)) *
        ∏ i ∈ range m, ((1 - a ^ (4 * ((i : ℤ) + 1 + N))) * (1 - a ^ (4 * ((i : ℤ) + 1 - N)))) := by
    rw [h1, h2, hqn, prod_mul_distrib, mul_assoc]
  -- both are the sum of the first `max r n` terms
  rw [leftTrefoilSum, EichlerIntegral.trefoilSum, ← sum_congr rfl fun m _ => h3 m]
  rw [sum_subset (range_mono (le_max_left r n)) fun m _ hm => ?_,
    sum_subset (range_mono (le_max_right r n)) fun m _ hm => ?_]
  · have hq' : ((q ^ (1 - n : ℤ) : Kˣ) : K) * (q : K) ^ (n - 1) = 1 := by
      rw [hqz, hqn, ← zpow_add₀ h0, Nat.cast_sub hn, Nat.cast_one]
      ring_nf
      exact zpow_zero a
    have hm' : n ≤ m := by simpa using hm
    have h4 : Ring.qPochhammer ((q ^ (1 - n : ℤ) : Kˣ) : K) q m = 0 :=
      prod_eq_zero (i := n - 1) (mem_range.2 (by omega)) (sub_eq_zero.2 hq'.symm)
    rw [h4, mul_zero]
  · obtain ⟨i, hi, hi'⟩ := prod_eq_zero_iff.1
      (EichlerIntegral.prod_range_one_sub_zpow_eq_zero ha hr (1 + N))
    rw [h1, prod_eq_zero (i := i) (mem_range.2 ((mem_range.1 hi).trans_le (by simpa using hm)))
      (by rw [← hi', add_assoc]), mul_zero, zero_mul]

end Published3.Links.TrefoilSum
