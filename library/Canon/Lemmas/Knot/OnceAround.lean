/-
Closed curves on a torus of revolution that wind once around the axis.
-/
import Canon.Lemmas.Knot.StandardCurves

/-!
# Torus curves that wind once around the axis

The trefoil curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` winds twice around the
axis of its torus and three times around the core.  The curves of this file,

`t ↦ ((a + b cos 3t) cos t, (a + b cos 3t) sin t, b sin 3t)` with `|b| < a`,

wind once around the axis: the angle around the axis is the parameter, so each of them is an
embedded closed curve, and shrinking `b` to `0` deforms it through such curves into a round circle
of the plane `z = 0`.

## Main definitions and results

* `Knot.onceAroundFamily a b`: the curve with the parameters `a` and `b`; smooth jointly with
  smooth parameters, periodic, and for `|b| < a` with nowhere vanishing velocity and injective
  modulo the period.
* `Knot.onceAroundCurve`: the case `a = 2`, `b = 1`, on the torus of the trefoil curve.
* `Knot.onceAroundFamily_one_zero`: the case `a = 1`, `b = 0` is the plane circle.
-/

open scoped ContDiff

noncomputable section

namespace Knot

/-- The closed curve `t ↦ ((a + b cos 3t) cos t, (a + b cos 3t) sin t, b sin 3t)`.  For `|b| < a`
it lies on the torus of revolution with core radius `a` and tube radius `|b|`, winds once around
the axis and three times around the core. -/
def onceAroundFamily (a b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(a + b * Real.cos (3 * t)) * Real.cos t, (a + b * Real.cos (3 * t)) * Real.sin t,
    b * Real.sin (3 * t)]

/-- The closed curve `t ↦ ((2 + cos 3t) cos t, (2 + cos 3t) sin t, sin 3t)`: it lies on the torus
of the trefoil curve, but winds once around the axis instead of twice. -/
def onceAroundCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + Real.cos (3 * t)) * Real.cos t, (2 + Real.cos (3 * t)) * Real.sin t,
    Real.sin (3 * t)]

/-- The curve with `a = 2` and `b = 1` is `onceAroundCurve`. -/
theorem onceAroundFamily_two_one : onceAroundFamily 2 1 = onceAroundCurve := by
  funext t
  simp [onceAroundFamily, onceAroundCurve]

/-- The curve with `a = 1` and `b = 0` is the unit circle of the plane `z = 0`. -/
theorem onceAroundFamily_one_zero : onceAroundFamily 1 0 = unknotCurve := by
  funext t
  simp [onceAroundFamily, unknotCurve]

/-- For `|b| < a` the distance `a + b cos 3t` of the curve from the axis is positive. -/
theorem onceAroundFamily_radius_pos {a b : ℝ} (h : |b| < a) (t : ℝ) :
    0 < a + b * Real.cos (3 * t) := by
  have h1 : |b * Real.cos (3 * t)| ≤ |b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_cos_le_one _)
  have h2 := neg_abs_le (b * Real.cos (3 * t))
  linarith

/-- The curves depend smoothly on the parameter of the curve and on a parameter through which
`a` and `b` vary smoothly, jointly. -/
theorem contDiff_onceAroundFamily_uncurry {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => onceAroundFamily (a p.1) (b p.1) p.2 := by
  rw [contDiff_euclidean]
  have c3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos (3 * p.2)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have s3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.sin (3 * p.2)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have c1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos p.2) := Real.contDiff_cos.comp contDiff_snd
  have s1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.sin p.2) := Real.contDiff_sin.comp contDiff_snd
  have ha' : ContDiff ℝ ∞ (fun p : ℝ × ℝ => a p.1) := ha.comp contDiff_fst
  have hb' : ContDiff ℝ ∞ (fun p : ℝ × ℝ => b p.1) := hb.comp contDiff_fst
  intro i
  fin_cases i
  · exact (ha'.add (hb'.mul c3)).mul c1
  · exact (ha'.add (hb'.mul c3)).mul s1
  · exact hb'.mul s3

/-- Each curve is smooth. -/
theorem contDiff_onceAroundFamily (a b : ℝ) : ContDiff ℝ ∞ (onceAroundFamily a b) := by
  rw [contDiff_euclidean]
  have c3 : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (3 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have s3 : ContDiff ℝ ∞ (fun t : ℝ => Real.sin (3 * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  intro i
  fin_cases i
  · exact (contDiff_const.add (contDiff_const.mul c3)).mul Real.contDiff_cos
  · exact (contDiff_const.add (contDiff_const.mul c3)).mul Real.contDiff_sin
  · exact contDiff_const.mul s3

/-- Each curve has period `2π`. -/
theorem periodic_onceAroundFamily (a b : ℝ) :
    Function.Periodic (onceAroundFamily a b) (2 * Real.pi) := by
  intro t
  have h3 : 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℕ) * (2 * Real.pi) := by push_cast; ring
  simp only [onceAroundFamily, h3, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of a curve. -/
theorem hasDerivAt_onceAroundFamily (a b t : ℝ) : HasDerivAt (onceAroundFamily a b)
    (!₂[b * (-(3 * Real.sin (3 * t))) * Real.cos t
        + (a + b * Real.cos (3 * t)) * (-Real.sin t),
      b * (-(3 * Real.sin (3 * t))) * Real.sin t + (a + b * Real.cos (3 * t)) * Real.cos t,
      b * (3 * Real.cos (3 * t))] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (((hasDerivAt_cos_mul 3 t).const_mul b).const_add a).mul (Real.hasDerivAt_cos t)
  · exact (((hasDerivAt_cos_mul 3 t).const_mul b).const_add a).mul (Real.hasDerivAt_sin t)
  · exact (hasDerivAt_sin_mul 3 t).const_mul b

/-- For `|b| < a` the velocity vanishes nowhere: its horizontal part has squared length
`9 b² sin² 3t + (a + b cos 3t)² > 0`. -/
theorem deriv_onceAroundFamily_ne_zero {a b : ℝ} (h : |b| < a) (t : ℝ) :
    deriv (onceAroundFamily a b) t ≠ 0 := by
  rw [(hasDerivAt_onceAroundFamily a b t).deriv]
  intro h'
  have h0 : b * (-(3 * Real.sin (3 * t))) * Real.cos t
      + (a + b * Real.cos (3 * t)) * (-Real.sin t) = 0 :=
    congrFun (congrArg WithLp.ofLp h') 0
  have h1 : b * (-(3 * Real.sin (3 * t))) * Real.sin t
      + (a + b * Real.cos (3 * t)) * Real.cos t = 0 :=
    congrFun (congrArg WithLp.ofLp h') 1
  have hcs := Real.sin_sq_add_cos_sq t
  have hpos := onceAroundFamily_radius_pos h t
  have key : (b * (-(3 * Real.sin (3 * t))) * Real.cos t
        + (a + b * Real.cos (3 * t)) * (-Real.sin t)) ^ 2
      + (b * (-(3 * Real.sin (3 * t))) * Real.sin t
        + (a + b * Real.cos (3 * t)) * Real.cos t) ^ 2
      = ((3 * b * Real.sin (3 * t)) ^ 2 + (a + b * Real.cos (3 * t)) ^ 2)
        * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
  rw [h0, h1, hcs] at key
  nlinarith [sq_nonneg (3 * b * Real.sin (3 * t)), sq_pos_of_pos hpos]

/-- For `|b| < a` the curve is injective modulo its period: the distance to the axis is positive
and the direction of the horizontal part gives `cos t` and `sin t`. -/
theorem onceAroundFamily_injective {a b : ℝ} (h : |b| < a) {s t : ℝ}
    (hst : onceAroundFamily a b s = onceAroundFamily a b t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : (a + b * Real.cos (3 * s)) * Real.cos s
      = (a + b * Real.cos (3 * t)) * Real.cos t := congrFun (congrArg WithLp.ofLp hst) 0
  have h1 : (a + b * Real.cos (3 * s)) * Real.sin s
      = (a + b * Real.cos (3 * t)) * Real.sin t := congrFun (congrArg WithLp.ofLp hst) 1
  have hps := onceAroundFamily_radius_pos h s
  have hpt := onceAroundFamily_radius_pos h t
  have hsq : (a + b * Real.cos (3 * s)) ^ 2 = (a + b * Real.cos (3 * t)) ^ 2 := by
    have e1 : (a + b * Real.cos (3 * s)) ^ 2 = ((a + b * Real.cos (3 * s)) * Real.cos s) ^ 2
        + ((a + b * Real.cos (3 * s)) * Real.sin s) ^ 2 := by
      linear_combination (-(a + b * Real.cos (3 * s)) ^ 2) * Real.sin_sq_add_cos_sq s
    have e2 : (a + b * Real.cos (3 * t)) ^ 2 = ((a + b * Real.cos (3 * t)) * Real.cos t) ^ 2
        + ((a + b * Real.cos (3 * t)) * Real.sin t) ^ 2 := by
      linear_combination (-(a + b * Real.cos (3 * t)) ^ 2) * Real.sin_sq_add_cos_sq t
    rw [e1, e2, h0, h1]
  have hr : a + b * Real.cos (3 * s) = a + b * Real.cos (3 * t) := by nlinarith
  rw [hr] at h0 h1
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hpt.ne' h0)
    (mul_left_cancel₀ hpt.ne' h1)

/-- The curve `onceAroundCurve` is smooth. -/
theorem contDiff_onceAroundCurve : ContDiff ℝ ∞ onceAroundCurve :=
  onceAroundFamily_two_one ▸ contDiff_onceAroundFamily 2 1

/-- The curve `onceAroundCurve` has period `2π`. -/
theorem periodic_onceAroundCurve : Function.Periodic onceAroundCurve (2 * Real.pi) :=
  onceAroundFamily_two_one ▸ periodic_onceAroundFamily 2 1

/-- The velocity of `onceAroundCurve` vanishes nowhere. -/
theorem deriv_onceAroundCurve_ne_zero (t : ℝ) : deriv onceAroundCurve t ≠ 0 :=
  onceAroundFamily_two_one ▸ deriv_onceAroundFamily_ne_zero (a := 2) (b := 1) (by norm_num) t

/-- The curve `onceAroundCurve` is injective modulo its period. -/
theorem onceAroundCurve_injective {s t : ℝ} (h : onceAroundCurve s = onceAroundCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  onceAroundFamily_injective (a := 2) (b := 1) (by norm_num)
    (by rw [onceAroundFamily_two_one]; exact h)

/-- For `v` in `[0, 1]` the parameters `a = 2 - v` and `b = 1 - v` satisfy `|b| < a`: they run
from the curve `onceAroundCurve` to the plane circle. -/
theorem abs_one_sub_lt_two_sub {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) : |1 - v| < 2 - v := by
  rw [abs_of_nonneg (by linarith [hv.2])]
  linarith

end Knot

end
