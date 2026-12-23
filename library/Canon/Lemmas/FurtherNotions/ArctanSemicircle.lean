/-
A semicircle on a spectral curve on the sphere.
-/
import Canon.Lemmas.FurtherTheory.ArctanCurve.Curve
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The semicircle from `a` to `-a` on the curve `u = i arctan s²`, `v = -2i arctan s`

The function `u` has the same value at both ends, which are different points.

## Main results

* `FurtherNotions.ArctanSemicircle.exp_branch`: a branch of `log ℓ` along it.
* `FurtherNotions.ArctanSemicircle.integral_du`: the integral of `du` along it is zero.
-/

noncomputable section

open Set TopologicalRecursion
open scoped Manifold OnePoint Real

namespace FurtherNotions.ArctanSemicircle

open Canon.Models.RiemannSphereOnePoint FurtherTheory

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The points `a exp (πit)`. -/
def arc (a t : ℝ) : ℂ := a * Complex.exp (t * (π * Complex.I))

/-- The semicircle on the sphere. -/
def path (a t : ℝ) : OnePoint ℂ := arc a t

/-- A branch of `v` along it, for `a < 1`. -/
def branch (a t : ℝ) : ℂ :=
  π / 2 * Complex.I + Complex.log (1 - Complex.I * arc a t) - Complex.log (1 + Complex.I * arc a t)

/-- The function `u` along it. -/
def potential (a t : ℝ) : ℂ := (Complex.log (1 + Complex.I * arc a t ^ 2) -
  Complex.log (1 - Complex.I * arc a t ^ 2)) / 2

variable {a : ℝ}

/-- The derivative of the points. -/
theorem hasDerivAt_arc (a t : ℝ) : HasDerivAt (arc a) (π * Complex.I * arc a t) t := by
  have h := (((hasDerivAt_id t).ofReal_comp.mul_const (π * Complex.I)).cexp).const_mul (a : ℂ)
  refine h.congr_deriv ?_
  simp only [arc, id]
  push_cast
  ring

/-- The velocity of the semicircle. -/
theorem velocity_path (a t : ℝ) : velocity (path a) t = π * Complex.I * arc a t := by
  have h : extChartAt 𝓘(ℂ) (path a t) ∘ path a = arc a := funext fun r => chartZero_coe _
  rw [velocity, h, (hasDerivAt_arc a t).deriv]

variable (ha : 0 < a) (ha1 : a < 1)
include ha

/-- The points lie on a circle. -/
theorem norm_arc (t : ℝ) : ‖arc a t‖ = a := by
  rw [arc, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
    show (t : ℂ) * (π * Complex.I) = ((t * π : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- They are not zero. -/
theorem arc_ne_zero (t : ℝ) : arc a t ≠ 0 := fun h => by
  have := norm_arc ha t
  rw [h, norm_zero] at this
  exact ha.ne this

include ha1

/-- The powers of the points are small. -/
theorem mem_slitPlane {c : ℂ} (hc : ‖c‖ = 1) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    1 + c * arc a t ^ n ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one (by
    rw [norm_mul, hc, one_mul, norm_pow, norm_arc ha]
    exact pow_lt_one₀ ha.le ha1 hn)

/-- The function `v` along the semicircle is a branch of `log ℓ`. -/
theorem exp_branch (t : ℝ) : Complex.exp (branch a t) = ArctanCurve.ℓ (path a t) := by
  have h1 := Complex.slitPlane_ne_zero
    (mem_slitPlane ha ha1 (c := Complex.I) (by simp) one_ne_zero t)
  have h2 := Complex.slitPlane_ne_zero
    (mem_slitPlane ha ha1 (c := -Complex.I) (by simp) one_ne_zero t)
  rw [pow_one] at h1 h2
  rw [neg_mul, ← sub_eq_add_neg] at h2
  show _ = (1 - Complex.I * arc a t) / (arc a t - Complex.I)
  rw [branch, Complex.exp_sub, Complex.exp_add, Complex.exp_log h1, Complex.exp_log h2,
    Complex.exp_pi_div_two_mul_I]
  have h3 : arc a t - Complex.I = -Complex.I * (1 + Complex.I * arc a t) := by
    linear_combination arc a t * Complex.I_sq
  rw [h3, div_eq_div_iff h1 (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) h1)]
  linear_combination (-(1 - Complex.I * arc a t) * (1 + Complex.I * arc a t)) * Complex.I_sq

/-- It is continuous. -/
theorem continuous_branch : Continuous (branch a) := by
  have hc : Continuous (arc a) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_arc a t).continuousAt
  have h1 := fun t => mem_slitPlane ha ha1 (c := Complex.I) (by simp) one_ne_zero t
  have h2 := fun t => mem_slitPlane ha ha1 (c := -Complex.I) (by simp) one_ne_zero t
  simp only [pow_one, neg_mul, ← sub_eq_add_neg] at h1 h2
  exact (continuous_const.add (Continuous.clog (by fun_prop) h2)).sub
    (Continuous.clog (by fun_prop) h1)

/-- The derivative of `u` along the semicircle. -/
theorem hasDerivAt_potential (t : ℝ) :
    HasDerivAt (potential a) (ArctanCurve.curve.du (path a t) * velocity (path a) t) t := by
  have h1 := mem_slitPlane ha ha1 (c := Complex.I) (by simp) two_ne_zero t
  have h2 := mem_slitPlane ha ha1 (c := -Complex.I) (by simp) two_ne_zero t
  have h3 := mem_slitPlane ha ha1 (c := 1) (by simp) four_ne_zero t
  rw [neg_mul, ← sub_eq_add_neg] at h2
  have h4 := ((hasDerivAt_arc a t).fun_pow 2).const_mul Complex.I
  refine ((((h4.const_add 1).clog_real h1).sub ((h4.const_sub 1).clog_real h2)).div_const
    2).congr_deriv ?_
  rw [velocity_path, ArctanCurve.curve_du]
  show _ = 2 * Complex.I * arc a t / (1 + arc a t ^ 4) * _
  replace h1 := Complex.slitPlane_ne_zero h1
  replace h2 := Complex.slitPlane_ne_zero h2
  replace h3 := Complex.slitPlane_ne_zero h3
  rw [one_mul] at h3
  have h5 : 1 + arc a t ^ 4 = (1 + Complex.I * arc a t ^ 2) * (1 - Complex.I * arc a t ^ 2) := by
    linear_combination (arc a t ^ 4) * Complex.I_sq
  rw [h5]
  field_simp
  ring

/-- The function `u` is the same at both ends. -/
theorem integral_du :
    ∫ t in (0 : ℝ)..1, ArctanCurve.curve.du (path a t) * velocity (path a) t = 0 := by
  have h1 : ∀ t, ArctanCurve.curve.du (path a t) * velocity (path a) t =
      2 * Complex.I * arc a t / (1 + arc a t ^ 4) * (π * Complex.I * arc a t) := fun t => by
    rw [velocity_path, ArctanCurve.curve_du]
    rfl
  have h2 : Continuous fun t => ArctanCurve.curve.du (path a t) * velocity (path a) t := by
    have hc : Continuous (arc a) := continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_arc a t).continuousAt
    simp only [h1]
    refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_) (by fun_prop)
    have h3 := Complex.slitPlane_ne_zero (mem_slitPlane ha ha1 (c := 1) (by simp) four_ne_zero t)
    rwa [one_mul] at h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_potential ha ha1 t)
    (h2.intervalIntegrable _ _)]
  have h3 : arc a 1 ^ 2 = arc a 0 ^ 2 := by
    simp [arc, Complex.exp_pi_mul_I]
  rw [potential, potential, h3, sub_self]

end FurtherNotions.ArctanSemicircle

end
