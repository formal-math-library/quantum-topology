/-
The consequences of the rank formula for surgeries with one numerator.
-/
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing ranks of surgeries with one numerator

The rank of the hat group of a surgery with coefficient `p / q`, `q > 0`, is
`p + 2 max 0 (e q - p) + q R`, with `e = max (2 ν - 1) 0` and `R ≥ 0`
(`KnotFloer.HatCone.coneRank_eq`).  As a function of `q` it increases, strictly unless it is `|p|`.

## Main results

* `KnotFloer.HatCone.rank_eq_natAbs_of_same_numerator`: equal ranks at two denominators force an
  L-space.
* `KnotFloer.HatCone.eq_of_rank_eq_of_nu_zero`: for `ν = 0` and `R > 0` the rank determines the
  denominator up to sign.
-/

namespace KnotFloer.HatCone

/-- If the rank takes one value at the denominators `q < q'`, it is `|p|`: the surgeries are
L-spaces. -/
theorem rank_eq_natAbs_of_lt {p q q' e R : ℤ} (hq : 0 < q) (hlt : q < q') (he : 0 ≤ e)
    (hR : 0 ≤ R)
    (h : p + 2 * max 0 (e * q - p) + q * R = p + 2 * max 0 (e * q' - p) + q' * R) :
    R = 0 ∧ p + 2 * max 0 (e * q - p) + q * R = |p| := by
  have h1 : e * q ≤ e * q' := mul_le_mul_of_nonneg_left hlt.le he
  have h2 : max 0 (e * q - p) ≤ max 0 (e * q' - p) := max_le_max le_rfl (by omega)
  have hR0 : R = 0 := le_antisymm (by nlinarith) hR
  subst hR0
  refine ⟨rfl, ?_⟩
  simp only [mul_zero, add_zero] at h ⊢
  rcases eq_or_lt_of_le he with rfl | he'
  · rw [zero_mul, zero_sub]
    rcases le_or_gt 0 p with hp | hp
    · rw [abs_of_nonneg hp, max_eq_left (by omega)]; ring
    · rw [abs_of_neg hp, max_eq_right (by omega)]; ring
  · have h3 : e * q < e * q' := mul_lt_mul_of_pos_left hlt he'
    have h4 : 0 < e * q := mul_pos he' hq
    have h5 : e * q' - p ≤ 0 := by
      by_contra h5
      have := max_eq_right (le_of_lt (not_le.1 h5))
      rcases max_cases 0 (e * q - p) with ⟨h6, -⟩ | ⟨h6, -⟩ <;> omega
    rw [max_eq_left (by omega), abs_of_nonneg (by omega)]
    ring

/-- Equal ranks at two different positive denominators force an L-space. -/
theorem rank_eq_natAbs_of_same_numerator {p q q' e R : ℤ} (hq : 0 < q) (hq' : 0 < q')
    (hne : q ≠ q') (he : 0 ≤ e) (hR : 0 ≤ R)
    (h : p + 2 * max 0 (e * q - p) + q * R = p + 2 * max 0 (e * q' - p) + q' * R) :
    R = 0 ∧ p + 2 * max 0 (e * q - p) + q * R = |p| := by
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact rank_eq_natAbs_of_lt hq h' he hR h
  · obtain ⟨h1, h2⟩ := rank_eq_natAbs_of_lt hq' h' he hR h.symm
    exact ⟨h1, h.trans h2⟩

/-- For `ν = 0` the rank at `p / q` is `|p| + |q| R`, so for `R ≠ 0` it determines `|q|`. -/
theorem eq_of_rank_eq_of_nu_zero {p p' q q' R : ℤ} (hp : |p| = |p'|) (hR : R ≠ 0)
    (h : p + 2 * max 0 (0 * q - p) + q * R = p' + 2 * max 0 (0 * q' - p') + q' * R) : q = q' := by
  have key : ∀ x y : ℤ, x + 2 * max 0 (0 * y - x) = |x| := fun x y => by
    rw [zero_mul, zero_sub]
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left (by omega)]; ring
    · rw [abs_of_neg hx, max_eq_right (by omega)]; ring
  rw [key, key, hp] at h
  exact mul_right_cancel₀ hR (by omega)

end KnotFloer.HatCone
