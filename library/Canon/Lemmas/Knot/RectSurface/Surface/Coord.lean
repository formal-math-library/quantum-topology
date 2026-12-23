/-
A coordinate in which the level curves of the model are exact.
-/
import Canon.Lemmas.Knot.RectSurface.Model.Param
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The coordinate `x + i √(1 - x ²)`

On the first coordinate `x = cosh (u + i α)` of a level curve of the model, off the real axis, the
function `edgeExp x = x + i √(1 - x²)` is `exp (u + i α)` for `0 < α < π` and `exp (-u - i α)` for
`-π < α < 0`.  So its norm and its argument read off the level and the position on the curve.

* `Knot.SpineModel.log_norm_edgeExp_cosh`, `Knot.SpineModel.arg_edgeExp_cosh`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Complex
open scoped ContDiff Real

noncomputable section

namespace Knot.SpineModel

/-- The function `x + i √(1 - x²)`. -/
def edgeExp (x : ℂ) : ℂ := x + I * sqrtC (1 - x * x)

theorem sqrtC_eq_of_mul_self {w z : ℂ} (hw : 0 < w.re) (h : w * w = z) : sqrtC z = w := by
  have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw
  subst h
  rcases mul_self_eq_mul_self_iff.1 (sqrtC_mul_self (mul_ne_zero hw0 hw0)) with e | e
  · exact e
  have hneg : (sqrtC (w * w)).re < 0 := by rw [e, neg_re]; linarith
  have h1 : (log (w * w) / 2).im = (w * w).arg / 2 := by simp [log_im]
  have h2 : 0 ≤ Real.cos ((w * w).arg / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(neg_pi_lt_arg (w * w))],
      by linarith [arg_le_pi (w * w)]⟩
  rw [sqrtC, exp_re, h1] at hneg
  linarith [mul_nonneg (Real.exp_pos (log (w * w) / 2).re).le h2]

theorem contDiffAt_edgeExp {x : ℂ} (hx : 1 - x * x ∈ slitPlane) :
    ContDiffAt ℂ ω edgeExp x :=
  contDiffAt_id.add (contDiffAt_const.mul
    (ContDiffAt.comp (g := sqrtC) x (contDiffAt_sqrtC hx)
      (contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_id))))

theorem edgeExp_cos {ζ : ℂ} (h : 0 < (sin ζ).re) : edgeExp (cos ζ) = exp (ζ * I) := by
  have e : sqrtC (1 - cos ζ * cos ζ) = sin ζ :=
    sqrtC_eq_of_mul_self h (by linear_combination (sin_sq_add_cos_sq ζ))
  rw [edgeExp, e, exp_mul_I]
  ring

theorem edgeExp_cosh_of_pos {u α : ℝ} (h0 : 0 < α) (h1 : α < π) :
    edgeExp (cosh ((u : ℂ) + α * I)) = exp ((u : ℂ) + α * I) := by
  have e : (u : ℂ) + α * I = ((α : ℂ) - u * I) * I := by
    linear_combination (u : ℂ) * I_mul_I
  have hs : 0 < (sin ((α : ℂ) - u * I)).re := by
    rw [show (α : ℂ) - u * I = α + (-u : ℝ) * I by push_cast; ring, sin_add_mul_I,
      ← ofReal_sin, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_mul, ← ofReal_mul]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, zero_mul, sub_self, add_zero,
      Real.cosh_neg]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi h0 h1) (Real.cosh_pos u)
  rw [e, cosh_mul_I, edgeExp_cos hs]

theorem edgeExp_cosh_of_neg {u α : ℝ} (h0 : -π < α) (h1 : α < 0) :
    edgeExp (cosh ((u : ℂ) + α * I)) = exp (-((u : ℂ) + α * I)) := by
  have h := edgeExp_cosh_of_pos (u := -u) (neg_pos.2 h1) (by linarith : -α < π)
  push_cast at h
  rw [show -(u : ℂ) + -(α : ℂ) * I = -((u : ℂ) + α * I) by ring, cosh_neg] at h
  exact h

theorem log_norm_edgeExp_cosh {u α : ℝ} (h : |α| < π) (h0 : α ≠ 0) :
    Real.log ‖edgeExp (cosh ((u : ℂ) + α * I))‖ = if 0 < α then u else -u := by
  rw [abs_lt] at h
  rcases h0.lt_or_gt with hn | hp
  · rw [if_neg hn.not_gt, edgeExp_cosh_of_neg h.1 hn, norm_exp, Real.log_exp]
    simp
  · rw [if_pos hp, edgeExp_cosh_of_pos hp h.2, norm_exp, Real.log_exp]
    simp

theorem arg_edgeExp_cosh {u α : ℝ} (h : |α| < π) (h0 : α ≠ 0) :
    (edgeExp (cosh ((u : ℂ) + α * I))).arg = |α| := by
  rw [abs_lt] at h
  rcases h0.lt_or_gt with hn | hp
  · have hi : (-((u : ℂ) + α * I)).im = -α := by simp
    rw [edgeExp_cosh_of_neg h.1 hn, arg_exp, abs_of_neg hn, hi]
    exact (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩
  · have hi : ((u : ℂ) + α * I).im = α := by simp
    rw [edgeExp_cosh_of_pos hp h.2, arg_exp, abs_of_pos hp, hi]
    exact (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩

end Knot.SpineModel

end
