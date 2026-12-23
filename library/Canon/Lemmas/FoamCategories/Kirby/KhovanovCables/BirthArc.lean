/-
The arc of a birth.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The arc of a birth

A smooth function of the time that grows from `-1` to `1`, and a smooth square root of it after a
change of the time to its square: where the function is the square of the distance from a circle,
the square root runs along the two circles that are born there.

## Main definitions

* `FoamCat.KirbyColour.birthLevel`: a smooth function from `-1` to `1`, with its zero at `0`.
* `FoamCat.KirbyColour.birthArc`: an odd smooth function with `birthArc u ^ 2 = birthLevel (u ^ 2)`.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FoamCat.KirbyColour

/-- The function `v² + b v`, with a bump `b` on the interval of half width `1 / 4`. -/
def birthBase (v : ℝ) : ℝ := v ^ 2 + expNegInvGlue (1 / 16 - v ^ 2)

/-- A smooth function from `-1` to `1` that increases on the interval of half width `1 / 4`. -/
def birthLevel (v : ℝ) : ℝ := v / √(birthBase v)

/-- A smooth square root of `v ↦ birthLevel v` in the parameter `u` with `v = u²`. -/
def birthArc (u : ℝ) : ℝ := u / √√(birthBase (u ^ 2))

theorem birthBase_pos (v : ℝ) : 0 < birthBase v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa [birthBase] using expNegInvGlue.pos_of_pos (show (0 : ℝ) < 16⁻¹ by norm_num)
  · exact add_pos_of_pos_of_nonneg (by positivity) (expNegInvGlue.nonneg _)

theorem birthBase_of_le {v : ℝ} (h : 1 / 4 ≤ |v|) : birthBase v = v ^ 2 := by
  rw [birthBase, expNegInvGlue.zero_of_nonpos, add_zero]
  nlinarith [sq_abs v]

theorem contDiff_birthBase : ContDiff ℝ ∞ birthBase :=
  (contDiff_id.pow 2).add (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))

theorem contDiff_birthLevel : ContDiff ℝ ∞ birthLevel :=
  contDiff_id.div (contDiff_birthBase.sqrt fun v => (birthBase_pos v).ne')
    fun v => (Real.sqrt_pos.2 (birthBase_pos v)).ne'

theorem contDiff_birthArc : ContDiff ℝ ∞ birthArc :=
  contDiff_id.div (((contDiff_birthBase.comp (contDiff_id.pow 2)).sqrt
    fun _ => (birthBase_pos _).ne').sqrt fun _ => (Real.sqrt_pos.2 (birthBase_pos _)).ne')
    fun _ => (Real.sqrt_pos.2 (Real.sqrt_pos.2 (birthBase_pos _))).ne'

theorem birthArc_sq (u : ℝ) : birthArc u ^ 2 = birthLevel (u ^ 2) := by
  rw [birthArc, birthLevel, div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]

theorem birthLevel_of_le {v : ℝ} (h : v ≤ -(1 / 4)) : birthLevel v = -1 := by
  have h' : |v| = -v := abs_of_nonpos (by linarith)
  rw [birthLevel, birthBase_of_le (by linarith), Real.sqrt_sq_eq_abs, h']
  exact div_neg_self (by linarith : v < 0).ne

theorem birthLevel_of_ge {v : ℝ} (h : 1 / 4 ≤ v) : birthLevel v = 1 := by
  have h' : |v| = v := abs_of_nonneg (by linarith)
  rw [birthLevel, birthBase_of_le (by linarith), Real.sqrt_sq_eq_abs, h']
  exact div_self (by linarith : 0 < v).ne'

theorem birthLevel_neg {v : ℝ} (h : v < 0) : birthLevel v < 0 :=
  div_neg_of_neg_of_pos h (Real.sqrt_pos.2 (birthBase_pos v))

theorem birthArc_neg (u : ℝ) : birthArc (-u) = -birthArc u := by
  rw [birthArc, birthArc, neg_sq, neg_div]

theorem birthArc_pos {u : ℝ} (h : 0 < u) : 0 < birthArc u :=
  div_pos h (Real.sqrt_pos.2 (Real.sqrt_pos.2 (birthBase_pos _)))

theorem birthArc_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : birthArc u = 1 := by
  have h1 : birthArc u ^ 2 = 1 := by
    rw [birthArc_sq, birthLevel_of_ge (by nlinarith)]
  exact (pow_eq_one_iff_of_nonneg (birthArc_pos (by linarith)).le two_ne_zero).1 h1

theorem birthArc_of_le {u : ℝ} (h : u ≤ -(1 / 2)) : birthArc u = -1 := by
  rw [← neg_neg u, birthArc_neg, birthArc_of_ge (by linarith)]

theorem deriv_birthLevel_pos {v : ℝ} (h : v ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    0 < deriv birthLevel v := by
  have hg : 0 < expNegInvGlue (1 / 16 - v ^ 2) :=
    expNegInvGlue.pos_of_pos (by nlinarith [h.1, h.2])
  have hb := birthBase_pos v
  have hs := Real.sqrt_pos.2 hb
  obtain ⟨d, hd0, hd⟩ : ∃ d, 0 ≤ d ∧ HasDerivAt birthBase (2 * v + d * -(2 * v)) v := by
    have h1 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
    have h2 := ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero
      (1 / 16 - v ^ 2)).hasDerivAt
    have h3 := h1.fun_add (h2.comp v (h1.const_sub (1 / 16)))
    exact ⟨_, expNegInvGlue.monotone.deriv_nonneg, h3⟩
  have hL : HasDerivAt birthLevel _ v := (hasDerivAt_id v).div (hd.sqrt hb.ne') hs.ne'
  rw [hL.deriv]
  refine div_pos ?_ (pow_pos hs 2)
  have key : 1 * √(birthBase v) - v * ((2 * v + d * -(2 * v)) / (2 * √(birthBase v))) =
      (expNegInvGlue (1 / 16 - v ^ 2) + v ^ 2 * d) / √(birthBase v) := by
    rw [eq_div_iff hs.ne', sub_mul, one_mul, Real.mul_self_sqrt hb.le, mul_div_assoc',
      div_mul_eq_mul_div, mul_div_mul_right _ _ hs.ne', birthBase]
    ring
  rw [id, key]
  positivity

theorem abs_birthArc_le (u : ℝ) : |birthArc u| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, birthArc_sq, birthLevel]
  refine div_le_one_of_le₀ (Real.le_sqrt_of_sq_le ?_) (Real.sqrt_nonneg _)
  exact le_add_of_nonneg_right (expNegInvGlue.nonneg _)

theorem deriv_birthArc_zero : 0 < deriv birthArc 0 := by
  have h0 : ContDiff ℝ ∞ fun u => √√(birthBase (u ^ 2)) :=
    ((contDiff_birthBase.comp (contDiff_id.pow 2)).sqrt fun _ => (birthBase_pos _).ne').sqrt
      fun _ => (Real.sqrt_pos.2 (birthBase_pos _)).ne'
  have h1 : HasDerivAt birthArc _ 0 := (hasDerivAt_id (0 : ℝ)).div
    (h0.differentiable (by simp) 0).hasDerivAt
    (Real.sqrt_pos.2 (Real.sqrt_pos.2 (birthBase_pos _))).ne'
  rw [h1.deriv]
  have h2 := Real.sqrt_pos.2 (Real.sqrt_pos.2 (birthBase_pos (0 ^ 2)))
  rw [id, zero_mul, sub_zero, one_mul]
  positivity

end FoamCat.KirbyColour

end
