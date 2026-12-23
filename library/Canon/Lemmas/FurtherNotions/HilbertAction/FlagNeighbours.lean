/-
The exponents of the slopes of two vectors of determinant 1 are neighbours.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagExponents
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagWords

/-!
# Slopes and neighbouring lists

## Main results

* `FurtherNotions.HilbertAction.neighbours_slopeExponents`: the exponents of two vectors of determinant
  `1` are neighbours.
* `FurtherNotions.HilbertAction.exists_add_eq_of_gcd_eq_one`: a primitive vector is the sum of two
  vectors of determinant `1`.
-/

namespace FurtherNotions.HilbertAction

/-- The exponents of two vectors of determinant `1` are neighbours. -/
theorem neighbours_slopeExponents {a a' : ℕ} {b b' : ℤ} (ha : 0 < a) (ha' : 0 < a')
    (h : a * b' - a' * b = 1) : Neighbours (slopeExponents a b) (slopeExponents a' b') := by
  induction hn : a + a' using Nat.strong_induction_on generalizing a a' b b' with
  | _ n ih =>
  rcases lt_trichotomy a a' with hlt | rfl | hlt
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h1 : (a : ℤ) * (b' - b) - ((c + 1 : ℕ) : ℤ) * b = 1 := by
      push_cast at h ⊢
      linarith
    have h2 := slopeExponents_add ha c.succ_pos h1
    rw [add_sub_cancel] at h2
    rw [add_assoc, h2]
    exact (ih _ (by omega) ha c.succ_pos h1 rfl).left
  · have h1 : (a : ℤ) * (b' - b) = 1 := by linarith
    have h2 : (a : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h1
    rw [h2, one_mul, sub_eq_iff_eq_add'] at h1
    obtain rfl : a = 1 := by exact_mod_cast h2
    rw [h1, slopeExponents_one, slopeExponents_one]
    exact .base b
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h1 : ((c + 1 : ℕ) : ℤ) * b' - a' * (b - b') = 1 := by
      push_cast at h ⊢
      linarith
    have h2 := slopeExponents_add c.succ_pos ha' h1
    rw [sub_add_cancel] at h2
    rw [add_assoc, add_comm a', h2]
    exact (ih _ (by omega) c.succ_pos ha' h1 rfl).right

/-- A primitive vector is the sum of two vectors of determinant `1`. -/
theorem exists_add_eq_of_gcd_eq_one {N : ℕ} (hN : 1 < N) {M : ℤ} (h : Int.gcd N M = 1) :
    ∃ (a a' : ℕ) (b b' : ℤ), 0 < a ∧ 0 < a' ∧ a * b' - a' * b = 1 ∧ a + a' = N ∧ b + b' = M := by
  have hN' : (1 : ℤ) < N := by exact_mod_cast hN
  have h1 := Int.gcd_eq_gcd_ab N M
  rw [h, Nat.cast_one] at h1
  have h2 := Int.emod_nonneg (Int.gcdB N M) (by omega : (N : ℤ) ≠ 0)
  have h3 := Int.emod_lt_of_pos (Int.gcdB N M) (by omega : (0 : ℤ) < N)
  have h4 := Int.mul_ediv_add_emod (Int.gcdB N M) N
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h2
  rw [ha] at h3 h4
  have h5 : (a : ℤ) * M - N * -(Int.gcdA N M + M * (Int.gcdB N M / N)) = 1 := by
    linear_combination -h1 + M * h4
  have h6 : a ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, zero_mul, zero_sub, ← mul_neg] at h5
    have := Int.eq_one_of_mul_eq_one_right (by omega) h5
    omega
  refine ⟨a, N - a, -(Int.gcdA N M + M * (Int.gcdB N M / N)),
    M + (Int.gcdA N M + M * (Int.gcdB N M / N)), by omega, by omega, ?_, by omega, by ring⟩
  rw [Nat.cast_sub (by omega)]
  linear_combination h5

end FurtherNotions.HilbertAction
