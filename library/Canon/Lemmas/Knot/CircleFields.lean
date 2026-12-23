/-
Vector fields along the unit circle of the plane in Euclidean 3-space: vertical fields without
zeros, with simple zeros and with double zeros, and the tangent field.
-/
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.Complex.Circle

/-!
# Vector fields along the plane unit circle

The unit circle of the plane `z = 0` is `Knot.CircleField.planeCircle`, a map from the circle
group to `ℝ³`; along `t ↦ exp (i t)` it is the curve `Knot.unknotCurve`.  This file gives four
vector fields along it and computes what a framing asks of them:

* `up`, the constant field `(0, 0, 1)`: normal to the circle, without zeros;
* `tilt`, the field `(0, 0, y)`: normal, with the two zeros `(±1, 0, 0)`, at which its derivative
  is `(0, 0, ±1)`;
* `tiltSq`, the field `(0, 0, y²)`: normal, with the same two zeros, at which its derivative
  vanishes;
* `tangent`, the field `(-y, x, 0)`: it is the velocity of the circle, so it is not normal;
* `step`, the field `(0, 0, 1)` on the half `y ≥ 0` of the circle and `(0, 0, 2)` on the other
  half: normal and without zeros, but not continuous.
-/

open scoped ContDiff InnerProductSpace Real

noncomputable section

namespace Knot.CircleField

/-- The unit circle of the plane `z = 0`, as a map from the circle group. -/
def planeCircle (z : Circle) : EuclideanSpace ℝ (Fin 3) := !₂[(z : ℂ).re, (z : ℂ).im, 0]

/-- The constant vertical field `(0, 0, 1)`. -/
def up (_ : Circle) : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

/-- The vertical field `(0, 0, y)` at the point `(x, y, 0)` of the circle. -/
def tilt (z : Circle) : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, (z : ℂ).im]

/-- The vertical field `(0, 0, y²)` at the point `(x, y, 0)` of the circle. -/
def tiltSq (z : Circle) : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, (z : ℂ).im ^ 2]

/-- The tangent field `(-y, x, 0)` at the point `(x, y, 0)` of the circle. -/
def tangent (z : Circle) : EuclideanSpace ℝ (Fin 3) := !₂[-(z : ℂ).im, (z : ℂ).re, 0]

/-- The vertical field that is `(0, 0, 1)` at the points `(x, y, 0)` of the circle with `y ≥ 0`
and `(0, 0, 2)` at the others. -/
def step (z : Circle) : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, if 0 ≤ (z : ℂ).im then 1 else 2]

/-- The real part of `exp (i t)` is `cos t`. -/
theorem re_exp (t : ℝ) : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of `exp (i t)` is `sin t`. -/
theorem im_exp (t : ℝ) : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- A point of the circle group with vanishing imaginary part is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_im_eq_zero {z : Circle} (h : (z : ℂ).im = 0) :
    z = 1 ∨ z = -1 := by
  have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  rw [h, mul_zero, add_zero] at hn
  rcases mul_self_eq_one_iff.mp hn with h1 | h1
  · exact Or.inl (Circle.ext (Complex.ext (by rw [h1, Circle.coe_one, Complex.one_re])
      (by rw [h, Circle.coe_one, Complex.one_im])))
  · exact Or.inr (Circle.ext (Complex.ext
      (by rw [h1, Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re])
      (by rw [h, Circle.coe_neg, Circle.coe_one, Complex.neg_im, Complex.one_im, neg_zero])))

/-! ### The circle -/

/-- Along `t ↦ exp (i t)` the circle is the curve `t ↦ (cos t, sin t, 0)`. -/
theorem planeCircle_exp : (fun t : ℝ => planeCircle (Circle.exp t)) = unknotCurve := by
  funext t
  rw [planeCircle, re_exp, im_exp, unknotCurve]

/-- The velocity of the circle at `exp (i t)` is `(-sin t, cos t, 0)`. -/
theorem deriv_planeCircle (t : ℝ) :
    deriv (fun s : ℝ => planeCircle (Circle.exp s)) t = !₂[-Real.sin t, Real.cos t, 0] := by
  rw [planeCircle_exp]
  exact (hasDerivAt_unknotCurve t).deriv

/-- The inner product of a vertical vector and a horizontal one vanishes. -/
theorem inner_vertical (a x y : ℝ) :
    ⟪(!₂[0, 0, a] : EuclideanSpace ℝ (Fin 3)), !₂[x, y, 0]⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]

/-- The inner product of two horizontal vectors. -/
theorem inner_horizontal (a b x y : ℝ) :
    ⟪(!₂[a, b, 0] : EuclideanSpace ℝ (Fin 3)), !₂[x, y, 0]⟫_ℝ = a * x + b * y := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- A vertical vector vanishes exactly when its height does. -/
theorem vertical_eq_zero_iff (a : ℝ) :
    (!₂[0, 0, a] : EuclideanSpace ℝ (Fin 3)) = 0 ↔ a = 0 := by
  constructor
  · intro h
    exact congrFun (congrArg WithLp.ofLp h) 2
  · rintro rfl
    ext i
    fin_cases i <;> rfl

/-! ### The constant vertical field -/

/-- The field `up` is smooth. -/
theorem contDiff_up : ContDiff ℝ ∞ fun t : ℝ => up (Circle.exp t) := contDiff_const

/-- The field `up` is normal to the circle. -/
theorem inner_up_deriv (t : ℝ) :
    ⟪up (Circle.exp t), deriv (fun s : ℝ => planeCircle (Circle.exp s)) t⟫_ℝ = 0 := by
  rw [deriv_planeCircle, up, inner_vertical]

/-- The field `up` has no zero. -/
theorem up_ne_zero (z : Circle) : up z ≠ 0 := fun h =>
  one_ne_zero ((vertical_eq_zero_iff 1).mp h)

/-! ### The vertical field with two simple zeros -/

/-- Along `t ↦ exp (i t)` the field `tilt` is `t ↦ (0, 0, sin t)`. -/
theorem tilt_exp : (fun t : ℝ => tilt (Circle.exp t)) = fun t => !₂[0, 0, Real.sin t] := by
  funext t
  rw [tilt, im_exp]

/-- The field `tilt` is smooth. -/
theorem contDiff_tilt : ContDiff ℝ ∞ fun t : ℝ => tilt (Circle.exp t) := by
  rw [tilt_exp, contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact Real.contDiff_sin

/-- The derivative of the field `tilt` at `exp (i t)` is `(0, 0, cos t)`. -/
theorem deriv_tilt (t : ℝ) :
    deriv (fun s : ℝ => tilt (Circle.exp s)) t = !₂[0, 0, Real.cos t] := by
  rw [tilt_exp]
  refine HasDerivAt.deriv (hasDerivAt_euclidean_iff.mpr fun i => ?_)
  fin_cases i
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact Real.hasDerivAt_sin t

/-- The field `tilt` is normal to the circle. -/
theorem inner_tilt_deriv (t : ℝ) :
    ⟪tilt (Circle.exp t), deriv (fun s : ℝ => planeCircle (Circle.exp s)) t⟫_ℝ = 0 := by
  rw [deriv_planeCircle, tilt, inner_vertical]

/-- The zeros of the field `tilt` are the points `1` and `-1`. -/
theorem tilt_eq_zero_iff (z : Circle) : tilt z = 0 ↔ z = 1 ∨ z = -1 := by
  rw [tilt, vertical_eq_zero_iff]
  refine ⟨eq_one_or_eq_neg_one_of_im_eq_zero, ?_⟩
  rintro (rfl | rfl)
  · rw [Circle.coe_one, Complex.one_im]
  · rw [Circle.coe_neg, Circle.coe_one, Complex.neg_im, Complex.one_im, neg_zero]

/-- The zeros of the field `tilt` are simple. -/
theorem deriv_tilt_ne_zero (t : ℝ) (h : tilt (Circle.exp t) = 0) :
    deriv (fun s : ℝ => tilt (Circle.exp s)) t ≠ 0 := by
  rw [deriv_tilt, Ne, vertical_eq_zero_iff]
  rw [tilt, vertical_eq_zero_iff, im_exp] at h
  intro hc
  have := Real.sin_sq_add_cos_sq t
  rw [h, hc] at this
  norm_num at this

/-! ### The vertical field with two double zeros -/

/-- Along `t ↦ exp (i t)` the field `tiltSq` is `t ↦ (0, 0, sin² t)`. -/
theorem tiltSq_exp :
    (fun t : ℝ => tiltSq (Circle.exp t)) = fun t => !₂[0, 0, Real.sin t ^ 2] := by
  funext t
  rw [tiltSq, im_exp]

/-- The field `tiltSq` is smooth. -/
theorem contDiff_tiltSq : ContDiff ℝ ∞ fun t : ℝ => tiltSq (Circle.exp t) := by
  rw [tiltSq_exp, contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact Real.contDiff_sin.pow 2

/-- The derivative of the field `tiltSq` at the zero `1 = exp 0` vanishes. -/
theorem deriv_tiltSq_zero : deriv (fun s : ℝ => tiltSq (Circle.exp s)) 0 = 0 := by
  rw [tiltSq_exp]
  have h : HasDerivAt (fun t : ℝ => (!₂[0, 0, Real.sin t ^ 2] : EuclideanSpace ℝ (Fin 3)))
      (!₂[0, 0, 2 * Real.sin 0 ^ 1 * Real.cos 0] : EuclideanSpace ℝ (Fin 3)) 0 :=
    hasDerivAt_euclidean_iff.mpr fun i => by
      fin_cases i
      · exact hasDerivAt_const 0 (0 : ℝ)
      · exact hasDerivAt_const 0 (0 : ℝ)
      · exact (Real.hasDerivAt_sin 0).pow 2
  rw [h.deriv, vertical_eq_zero_iff, Real.sin_zero]
  norm_num

/-- The field `tiltSq` is normal to the circle. -/
theorem inner_tiltSq_deriv (t : ℝ) :
    ⟪tiltSq (Circle.exp t), deriv (fun s : ℝ => planeCircle (Circle.exp s)) t⟫_ℝ = 0 := by
  rw [deriv_planeCircle, tiltSq, inner_vertical]

/-- The zeros of the field `tiltSq` are the points `1` and `-1`. -/
theorem tiltSq_eq_zero_iff (z : Circle) : tiltSq z = 0 ↔ z = 1 ∨ z = -1 := by
  rw [← tilt_eq_zero_iff, tiltSq, tilt, vertical_eq_zero_iff, vertical_eq_zero_iff]
  exact pow_eq_zero_iff two_ne_zero

/-- The field `tiltSq` vanishes at `1 = exp 0`. -/
theorem tiltSq_exp_zero : tiltSq (Circle.exp 0) = 0 := by
  rw [Circle.exp_zero]
  exact (tiltSq_eq_zero_iff 1).mpr (Or.inl rfl)

/-! ### The tangent field -/

/-- Along `t ↦ exp (i t)` the field `tangent` is `t ↦ (-sin t, cos t, 0)`. -/
theorem tangent_exp :
    (fun t : ℝ => tangent (Circle.exp t)) = fun t => !₂[-Real.sin t, Real.cos t, 0] := by
  funext t
  rw [tangent, im_exp, re_exp]

/-- The field `tangent` is smooth. -/
theorem contDiff_tangent : ContDiff ℝ ∞ fun t : ℝ => tangent (Circle.exp t) := by
  rw [tangent_exp, contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin.neg
  · exact Real.contDiff_cos
  · exact contDiff_const

/-- The inner product of the field `tangent` with the velocity of the circle is `1`. -/
theorem inner_tangent_deriv (t : ℝ) :
    ⟪tangent (Circle.exp t), deriv (fun s : ℝ => planeCircle (Circle.exp s)) t⟫_ℝ = 1 := by
  rw [deriv_planeCircle, tangent, im_exp, re_exp, inner_horizontal]
  linarith [Real.sin_sq_add_cos_sq t]

/-- The field `tangent` is orthogonal to the position vector of the circle. -/
theorem inner_tangent_planeCircle (z : Circle) : ⟪tangent z, planeCircle z⟫_ℝ = 0 := by
  rw [tangent, planeCircle, inner_horizontal]
  ring

/-- The field `tangent` has no zero. -/
theorem tangent_ne_zero (z : Circle) : tangent z ≠ 0 := fun h => by
  have h0 : -(z : ℂ).im = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (z : ℂ).re = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  rw [h1, neg_eq_zero.mp h0] at hn
  norm_num at hn

/-! ### The vertical field with a jump -/

/-- The field `step` is normal to the circle. -/
theorem inner_step_deriv (t : ℝ) :
    ⟪step (Circle.exp t), deriv (fun s : ℝ => planeCircle (Circle.exp s)) t⟫_ℝ = 0 := by
  rw [deriv_planeCircle, step, inner_vertical]

/-- The field `step` has no zero. -/
theorem step_ne_zero (z : Circle) : step z ≠ 0 := fun h => by
  rw [step, vertical_eq_zero_iff] at h
  split_ifs at h <;> norm_num at h

/-- The field `step` is not continuous: its height takes the values `1` and `2` only. -/
theorem not_continuous_step : ¬ Continuous fun t : ℝ => step (Circle.exp t) := fun h => by
  have hg : Continuous fun t : ℝ => if 0 ≤ Real.sin t then (1 : ℝ) else 2 := by
    have h2 :=
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp h
    refine h2.congr fun t => ?_
    simp only [Function.comp_apply, step, im_exp]
    rfl
  have hmem : (3 / 2 : ℝ) ∈ Set.Icc
      ((fun t : ℝ => if 0 ≤ Real.sin t then (1 : ℝ) else 2) (π / 2))
      ((fun t : ℝ => if 0 ≤ Real.sin t then (1 : ℝ) else 2) (-(π / 2))) := by
    simp only [Real.sin_pi_div_two, Real.sin_neg]
    norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ (π / 2) (-(π / 2)) hg hmem
  simp only at ht
  split_ifs at ht <;> norm_num at ht

end Knot.CircleField
