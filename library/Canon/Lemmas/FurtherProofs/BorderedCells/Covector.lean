/-
Covectors of the plane and complex structures.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.PlanarStructure

/-!
# Covectors and complex structures of the plane

The exterior product of two covectors of the plane is the difference of products of their values at
`1` and `i`.  Composition with a complex structure is symmetric for it, and for a structure that
keeps the orientation the product of a covector with its composition is negative definite, with a
bound that depends on the norm of the structure only.

## Main definitions

* `FurtherProofs.BorderedCells.wedge`: the exterior product.

## Main results

* `FurtherProofs.BorderedCells.wedge_comp_comm`: the symmetry.
* `FurtherProofs.BorderedCells.norm_sq_le_neg_wedge`: the bound.
-/

open Set
open BorderedFloer.CurveBootstrap (area)

noncomputable section

namespace FurtherProofs.BorderedCells

/-- The exterior product of two real covectors of the plane, read on `1` and `i`. -/
def wedge (a b : ℂ →L[ℝ] ℝ) : ℝ :=
  a 1 * b Complex.I - a Complex.I * b 1

/-- The product is additive in the second covector. -/
theorem wedge_add (a b c : ℂ →L[ℝ] ℝ) : wedge a (b + c) = wedge a b + wedge a c := by
  simp only [wedge, add_apply]
  ring

/-- The product goes with differences of the second covector. -/
theorem wedge_sub (a b c : ℂ →L[ℝ] ℝ) : wedge a (b - c) = wedge a b - wedge a c := by
  simp only [wedge, sub_apply]
  ring

/-- The product goes with negatives of the second covector. -/
theorem wedge_neg (a b : ℂ →L[ℝ] ℝ) : wedge a (-b) = -wedge a b := by
  simp only [wedge, neg_apply]
  ring

/-- The product is additive in the first covector. -/
theorem add_wedge (a b c : ℂ →L[ℝ] ℝ) : wedge (a + b) c = wedge a c + wedge b c := by
  simp only [wedge, add_apply]
  ring

/-- Multiples of the first covector. -/
theorem smul_wedge (r : ℝ) (a b : ℂ →L[ℝ] ℝ) : wedge (r • a) b = r * wedge a b := by
  simp only [wedge, smul_apply, smul_eq_mul]
  ring

/-- Multiples of the second covector. -/
theorem wedge_smul (r : ℝ) (a b : ℂ →L[ℝ] ℝ) : wedge a (r • b) = r * wedge a b := by
  simp only [wedge, smul_apply, smul_eq_mul]
  ring

/-- The product is at most twice the product of the norms. -/
theorem abs_wedge_le (a b : ℂ →L[ℝ] ℝ) : |wedge a b| ≤ 2 * (‖a‖ * ‖b‖) := by
  have h : ∀ c : ℂ →L[ℝ] ℝ, |c 1| ≤ ‖c‖ ∧ |c Complex.I| ≤ ‖c‖ := fun c =>
    ⟨by simpa using c.le_opNorm 1, by simpa using c.le_opNorm Complex.I⟩
  calc |wedge a b| ≤ |a 1 * b Complex.I| + |a Complex.I * b 1| := abs_sub _ _
    _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (h a).1 (h b).2 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul (h a).2 (h b).1 (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- A real linear map of the plane on a vector in coordinates. -/
theorem apply_eq_re_im {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (a : ℂ →L[ℝ] F) (v : ℂ) : a v = v.re • a 1 + v.im • a Complex.I := by
  conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by
    simp [Complex.real_smul, Complex.re_add_im]]
  rw [map_add, map_smul, map_smul]

/-- A complex structure of the plane has trace zero and determinant one. -/
theorem entries_of_sq {T : ℂ →L[ℝ] ℂ} (hT : ∀ v, T (T v) = -v) :
    (T 1).re + (T Complex.I).im = 0 ∧
      (T 1).re * (T Complex.I).im - (T 1).im * (T Complex.I).re = 1 := by
  have h1 := hT 1
  have h2 := hT Complex.I
  rw [apply_eq_re_im T (T 1)] at h1
  rw [apply_eq_re_im T (T Complex.I)] at h2
  have h11 := congrArg Complex.re h1
  have h12 := congrArg Complex.im h1
  have h21 := congrArg Complex.re h2
  have h22 := congrArg Complex.im h2
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, neg_zero] at h11 h12 h21 h22
  have hb : (T 1).im ≠ 0 := fun h0 => by
    rw [h0, zero_mul, add_zero] at h11
    nlinarith [mul_self_nonneg (T 1).re]
  have htr : (T 1).re + (T Complex.I).im = 0 := by
    refine (mul_eq_zero.1 (show (T 1).im * ((T 1).re + (T Complex.I).im) = 0 by
      linarith)).resolve_left hb
  refine ⟨htr, ?_⟩
  have : (T Complex.I).im = -(T 1).re := by linarith
  rw [this]
  linarith

/-- **Symmetry.**  Composition with a complex structure is symmetric for the product. -/
theorem wedge_comp_comm {T : ℂ →L[ℝ] ℂ} (hT : ∀ v, T (T v) = -v) (a b : ℂ →L[ℝ] ℝ) :
    wedge a (b.comp T) = wedge b (a.comp T) := by
  obtain ⟨htr, -⟩ := entries_of_sq hT
  simp only [wedge, ContinuousLinearMap.comp_apply]
  rw [apply_eq_re_im b (T 1), apply_eq_re_im b (T Complex.I), apply_eq_re_im a (T 1),
    apply_eq_re_im a (T Complex.I)]
  simp only [smul_eq_mul]
  linear_combination (a 1 * b Complex.I - a Complex.I * b 1) * htr

/-- **Positivity.**  For a complex structure that keeps the orientation the product of a covector
with its composition is negative definite. -/
theorem norm_sq_le_neg_wedge {T : ℂ →L[ℝ] ℂ} (hT : ∀ v, T (T v) = -v)
    (hpos : ∀ v, 0 ≤ area v (T v)) {M : ℝ} (hM : ‖T‖ ≤ M) (a : ℂ →L[ℝ] ℝ) :
    ‖a‖ ^ 2 ≤ 4 * M * -wedge a (a.comp T) := by
  obtain ⟨htr, hdet⟩ := entries_of_sq hT
  have h1 := hpos 1
  simp only [area, Complex.one_re, Complex.one_im, one_mul, zero_mul, sub_zero] at h1
  set p := (T 1).re
  set r := (T 1).im
  set q := (T Complex.I).re
  have hs : (T Complex.I).im = -p := by linarith
  rw [hs] at hdet
  have hr : r ≤ M := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
    ((by simpa using T.le_opNorm 1 : ‖T 1‖ ≤ ‖T‖).trans hM)
  have hq : -q ≤ M := ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans
    ((by simpa using T.le_opNorm Complex.I : ‖T Complex.I‖ ≤ ‖T‖).trans hM)
  have hrq : r * -q = 1 + p ^ 2 := by linarith
  have hr0 : 0 < r := lt_of_le_of_ne h1 fun h => by
    rw [← h] at hrq
    nlinarith [sq_nonneg p]
  have hq0 : 0 < -q := by
    by_contra h
    nlinarith [sq_nonneg p]
  have hM0 : 0 < M := hr0.trans_le hr
  have hw : -wedge a (a.comp T) =
      -q * a 1 ^ 2 + 2 * p * (a 1 * a Complex.I) + r * a Complex.I ^ 2 := by
    simp only [wedge, ContinuousLinearMap.comp_apply]
    rw [apply_eq_re_im a (T 1), apply_eq_re_im a (T Complex.I), hs]
    simp only [smul_eq_mul]
    ring
  -- completing the square in each variable
  have k1 : a 1 ^ 2 ≤ M * -wedge a (a.comp T) := by
    have e : r * -wedge a (a.comp T) = (r * a Complex.I + p * a 1) ^ 2 + a 1 ^ 2 := by
      rw [hw]
      linear_combination a 1 ^ 2 * hrq
    have hnn : 0 ≤ -wedge a (a.comp T) := by
      by_contra h
      nlinarith [sq_nonneg (r * a Complex.I + p * a 1), sq_nonneg (a 1)]
    nlinarith [sq_nonneg (r * a Complex.I + p * a 1)]
  have k2 : a Complex.I ^ 2 ≤ M * -wedge a (a.comp T) := by
    have e : -q * -wedge a (a.comp T) = (-q * a 1 + p * a Complex.I) ^ 2 + a Complex.I ^ 2 := by
      rw [hw]
      linear_combination a Complex.I ^ 2 * hrq
    have hnn : 0 ≤ -wedge a (a.comp T) := by
      by_contra h
      nlinarith [sq_nonneg (-q * a 1 + p * a Complex.I), sq_nonneg (a Complex.I)]
    nlinarith [sq_nonneg (-q * a 1 + p * a Complex.I)]
  have hn : ‖a‖ ≤ |a 1| + |a Complex.I| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [apply_eq_re_im a v, Real.norm_eq_abs]
    simp only [smul_eq_mul]
    calc |v.re * a 1 + v.im * a Complex.I| ≤ |v.re| * |a 1| + |v.im| * |a Complex.I| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ ‖v‖ * |a 1| + ‖v‖ * |a Complex.I| := by
          gcongr
          exacts [Complex.abs_re_le_norm v, Complex.abs_im_le_norm v]
      _ = _ := by ring
  have h4 : ‖a‖ ^ 2 ≤ 2 * (a 1 ^ 2 + a Complex.I ^ 2) := by
    calc ‖a‖ ^ 2 ≤ (|a 1| + |a Complex.I|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ 2 * (|a 1| ^ 2 + |a Complex.I| ^ 2) := by nlinarith [sq_nonneg (|a 1| - |a Complex.I|)]
      _ = _ := by rw [sq_abs, sq_abs]
  linarith

end FurtherProofs.BorderedCells
