import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Arcs over a closed curve of the plane

The curve `t (1 - t) (1 + t i)`, for `0 ≤ t ≤ 1`, is a regular simple closed curve through the
origin. Raised to the height `h t` it becomes an arc, whatever the function `h` with `h 0 ≠ h 1`.

## Main definitions

* `Published3.loopArc h`: the arc.
-/

open Set
open scoped ContDiff

namespace Published3

/-- The closed curve `t (1 - t) (1 + t i)` of the plane, raised to the height `h t`. -/
noncomputable def loopArc (h : ℝ → ℝ) (t : ℝ) : ℂ × ℝ :=
  ((t * (1 - t) : ℝ) + (t ^ 2 * (1 - t) : ℝ) * Complex.I, h t)

variable {h : ℝ → ℝ}

theorem loopArc_zero : loopArc h 0 = (0, h 0) := by simp [loopArc]

theorem loopArc_one : loopArc h 1 = (0, h 1) := by simp [loopArc]

/-- The real part of a point of the curve. -/
theorem loopArc_re (t : ℝ) : (loopArc h t).1.re = t * (1 - t) := by
  simp only [loopArc, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re]
  ring

/-- The imaginary part of a point of the curve. -/
theorem loopArc_im (t : ℝ) : (loopArc h t).1.im = t ^ 2 * (1 - t) := by
  simp only [loopArc, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im]
  ring

/-- The arc is smooth. -/
theorem contDiff_loopArc (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (loopArc h) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => t * (1 - t) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun t : ℝ => t ^ 2 * (1 - t) := by fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp h1).add
    ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const)).prodMk hh

/-- The arc is regular. -/
theorem derivWithin_loopArc_ne_zero (hh : ContDiff ℝ ∞ h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (loopArc h) (Icc 0 1) t ≠ 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * t) t :=
    ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv (by simp; ring)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (1 - t)) (2 * t - 3 * t ^ 2) t :=
    ((hasDerivAt_pow 2 t).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv (by simp; ring)
  have h3 : HasDerivAt (loopArc h) (((1 - 2 * t : ℝ) : ℂ) + (2 * t - 3 * t ^ 2 : ℝ) * Complex.I,
      deriv h t) t :=
    (h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).prodMk
      ((hh.differentiable (by simp)) t).hasDerivAt
  rw [h3.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  intro e
  have h1 := congrArg (fun p : ℂ × ℝ => p.1.re) e
  have h2 := congrArg (fun p : ℂ × ℝ => p.1.im) e
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re, Complex.add_im,
    Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im, Prod.fst_zero, Complex.zero_re,
    Complex.zero_im] at h1 h2
  nlinarith

/-- The arc does not meet itself. -/
theorem loopArc_injective (h01 : h 0 ≠ h 1) : Function.Injective (loopArc h) := by
  intro s t e
  have h1 := congrArg (fun p : ℂ × ℝ => p.1.re) e
  have h2 := congrArg (fun p : ℂ × ℝ => p.1.im) e
  have h3 : h s = h t := congrArg Prod.snd e
  simp only [loopArc_re, loopArc_im] at h1 h2
  have h4 : (s - t) * (s * (1 - s)) = 0 := by linear_combination h2 - t * h1
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact sub_eq_zero.1 h5
  · have h6 : t * (1 - t) = 0 := h1 ▸ h5
    rcases mul_eq_zero.1 h5 with rfl | h5 <;> rcases mul_eq_zero.1 h6 with rfl | h6
    · rfl
    · rw [← sub_eq_zero.1 h6] at h3
      exact absurd h3 h01
    · rw [← sub_eq_zero.1 h5] at h3
      exact absurd h3.symm h01
    · exact (sub_eq_zero.1 h5).symm.trans (sub_eq_zero.1 h6)

/-- The closed curve lies in the unit disc. -/
theorem loopArc_fst_mem_ball {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (loopArc h t).1 ∈ Metric.ball (0 : ℂ) 1 := by
  have h1 := Complex.norm_le_abs_re_add_abs_im (loopArc h t).1
  have h2 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  rw [loopArc_re, loopArc_im, abs_of_nonneg h2, abs_of_nonneg (by nlinarith [ht.1])] at h1
  rw [mem_ball_zero_iff]
  nlinarith [ht.1, ht.2, sq_nonneg (2 * t - 1)]

end Published3
