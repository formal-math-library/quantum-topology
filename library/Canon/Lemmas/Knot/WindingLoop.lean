/-
A knot that winds once about the vertical axis with varying angular speed.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Analysis.EuclideanDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Loops with varying angular speed

The knots `t ↦ ((2 + cos t) cos (t + a sin t), (2 + cos t) sin (t + a sin t), sin t)`: they miss
the vertical axis and wind once about it, at the angular speed `1 + a cos t`, so that for
`|a| = 1` they stand still in the angle at one time and for `|a| > 1` they run backwards for a
while.

## Main definitions

* `Knot.windingLoop a`: this knot.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The closed curve `t ↦ ((2 + cos t) cos (t + a sin t), (2 + cos t) sin (t + a sin t), sin t)`. -/
def windingCurve (a t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + Real.cos t) * Real.cos (t + a * Real.sin t),
    (2 + Real.cos t) * Real.sin (t + a * Real.sin t), Real.sin t]

/-- The velocity of the winding curve. -/
theorem hasDerivAt_windingCurve (a t : ℝ) :
    HasDerivAt (windingCurve a)
      !₂[-Real.sin t * Real.cos (t + a * Real.sin t) +
          (2 + Real.cos t) * (-Real.sin (t + a * Real.sin t) * (1 + a * Real.cos t)),
        -Real.sin t * Real.sin (t + a * Real.sin t) +
          (2 + Real.cos t) * (Real.cos (t + a * Real.sin t) * (1 + a * Real.cos t)),
        Real.cos t] t := by
  have hθ : HasDerivAt (fun s => s + a * Real.sin s) (1 + a * Real.cos t) t :=
    (hasDerivAt_id t).add ((Real.hasDerivAt_sin t).const_mul a)
  have hρ : HasDerivAt (fun s => 2 + Real.cos s) (-Real.sin t) t :=
    (Real.hasDerivAt_cos t).const_add 2
  have h : HasDerivAt (fun s => ![(2 + Real.cos s) * Real.cos (s + a * Real.sin s),
      (2 + Real.cos s) * Real.sin (s + a * Real.sin s), Real.sin s])
      ![-Real.sin t * Real.cos (t + a * Real.sin t) +
          (2 + Real.cos t) * (-Real.sin (t + a * Real.sin t) * (1 + a * Real.cos t)),
        -Real.sin t * Real.sin (t + a * Real.sin t) +
          (2 + Real.cos t) * (Real.cos (t + a * Real.sin t) * (1 + a * Real.cos t)),
        Real.cos t] t :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      · exact hρ.mul hθ.cos
      · exact hρ.mul hθ.sin
      · exact Real.hasDerivAt_sin t
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

/-- The knot `t ↦ ((2 + cos t) cos (t + a sin t), (2 + cos t) sin (t + a sin t), sin t)`. -/
def windingLoop (a : ℝ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => windingCurve a)
    (fun _ => by
      rw [contDiff_euclidean]
      intro i
      fin_cases i <;> simp [windingCurve] <;> fun_prop)
    (fun _ t => by
      have h : t + 2 * Real.pi + a * Real.sin t = t + a * Real.sin t + 2 * Real.pi := by ring
      simp [windingCurve, h])
    (fun _ t h => by
      rw [(hasDerivAt_windingCurve a t).deriv] at h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      simp at h0 h1 h2
      have hs : Real.sin t = 0 := by
        linear_combination (-Real.cos (t + a * Real.sin t)) * h0 -
          Real.sin (t + a * Real.sin t) * h1 -
          Real.sin t * Real.sin_sq_add_cos_sq (t + a * Real.sin t)
      have := Real.sin_sq_add_cos_sq t
      rw [hs, h2] at this
      norm_num at this)
    (fun i j s t h => by
      refine ⟨Subsingleton.elim i j, ?_⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      simp [windingCurve] at h0 h1 h2
      have hsq : (2 + Real.cos s) ^ 2 = (2 + Real.cos t) ^ 2 := by
        linear_combination
          ((2 + Real.cos s) * Real.cos (s + a * Real.sin s) +
            (2 + Real.cos t) * Real.cos (t + a * Real.sin t)) * h0 +
          ((2 + Real.cos s) * Real.sin (s + a * Real.sin s) +
            (2 + Real.cos t) * Real.sin (t + a * Real.sin t)) * h1 -
          (2 + Real.cos s) ^ 2 * Real.sin_sq_add_cos_sq (s + a * Real.sin s) +
          (2 + Real.cos t) ^ 2 * Real.sin_sq_add_cos_sq (t + a * Real.sin t)
      have hc : Real.cos s = Real.cos t := by
        have := (sq_eq_sq₀ (by linarith [Real.neg_one_le_cos s])
          (by linarith [Real.neg_one_le_cos t])).1 hsq
        linarith
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj hc h2)
      exact ⟨k, by rw [hk]; ring⟩)

/-- The angular velocity of the winding loop is `(2 + cos t) ^ 2 (1 + a cos t)`. -/
theorem windingLoop_angular (a : ℝ) (i : Fin 1) (t : ℝ) :
    windingLoop a i t 0 * deriv (windingLoop a i) t 1 -
        windingLoop a i t 1 * deriv (windingLoop a i) t 0 =
      (2 + Real.cos t) ^ 2 * (1 + a * Real.cos t) := by
  change windingCurve a t 0 * deriv (windingCurve a) t 1 -
    windingCurve a t 1 * deriv (windingCurve a) t 0 = _
  rw [(hasDerivAt_windingCurve a t).deriv]
  simp [windingCurve]
  linear_combination (2 + Real.cos t) ^ 2 * (1 + a * Real.cos t) *
    Real.sin_sq_add_cos_sq (t + a * Real.sin t)

/-- The squared distance of the winding loop from the axis is `(2 + cos t) ^ 2`. -/
theorem windingLoop_sq (a : ℝ) (i : Fin 1) (t : ℝ) :
    windingLoop a i t 0 ^ 2 + windingLoop a i t 1 ^ 2 = (2 + Real.cos t) ^ 2 := by
  change windingCurve a t 0 ^ 2 + windingCurve a t 1 ^ 2 = _
  simp [windingCurve]
  linear_combination (2 + Real.cos t) ^ 2 * Real.sin_sq_add_cos_sq (t + a * Real.sin t)

end Knot
