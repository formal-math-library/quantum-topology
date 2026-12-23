/-
A field along the hump that makes one full turn about it is a framing.
-/
import Canon.Topology.Knot.Kontsevich.Morse

/-!
# A turning field along the hump

Along the hump `z ↦ (re z, 0, im z + (re z)² - 1/2)`, a curve of the plane `y = 0`, the field

`z ↦ re z • (0, 1, 0) + im z • (re z (1 - 2 im z), 0, im z)`

turns once from the normal `(0, 1, 0)` of the plane through the normal
`(re z (1 - 2 im z), 0, im z)` of the hump inside the plane.  It is smooth and nowhere tangent to
the hump, so it frames it; the framing number is `-1`
(`Kontsevich.exists_gaussLinking_hump_fullTurn`).
-/

open scoped ContDiff

noncomputable section

namespace ParametrizedKnot

/-- The field along the hump that turns once about it is smooth. -/
theorem contDiff_hump_turnFrame : ContDiff ℝ ∞ fun t : ℝ =>
    (Circle.exp t : ℂ).re • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
      (Circle.exp t : ℂ).im • (!₂[(Circle.exp t : ℂ).re * (1 - 2 * (Circle.exp t : ℂ).im), 0,
        (Circle.exp t : ℂ).im] : EuclideanSpace ℝ (Fin 3)) := by
  have e : (fun t : ℝ => (Circle.exp t : ℂ).re • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
      (Circle.exp t : ℂ).im • (!₂[(Circle.exp t : ℂ).re * (1 - 2 * (Circle.exp t : ℂ).im), 0,
        (Circle.exp t : ℂ).im] : EuclideanSpace ℝ (Fin 3))) =
      fun t => !₂[Real.sin t * (Real.cos t * (1 - 2 * Real.sin t)), Real.cos t,
        Real.sin t * Real.sin t] := by
    funext t
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ext i
    fin_cases i <;> simp
  rw [e, contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin.mul (Real.contDiff_cos.mul
      (contDiff_const.sub (contDiff_const.mul Real.contDiff_sin)))
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin.mul Real.contDiff_sin

/-- The velocity of the hump, translated by any vector. -/
theorem hasDerivAt_hump_add (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun t : ℝ => hump (Circle.exp t) + a)
      (!₂[-Real.sin t, 0, Real.cos t + (-Real.sin t * Real.cos t + Real.cos t * -Real.sin t)] :
        EuclideanSpace ℝ (Fin 3)) t := by
  have e : (fun t : ℝ => hump (Circle.exp t) + a) = fun t =>
      (!₂[Real.cos t, 0, Real.sin t + Real.cos t * Real.cos t - 1 / 2] :
        EuclideanSpace ℝ (Fin 3)) + a := by
    funext s
    show (!₂[(Circle.exp s : ℂ).re, 0, (Circle.exp s : ℂ).im +
      (Circle.exp s : ℂ).re * (Circle.exp s : ℂ).re - 1 / 2] : EuclideanSpace ℝ (Fin 3)) + a = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [e]
  have hd : HasDerivAt (fun t => ![Real.cos t, 0, Real.sin t + Real.cos t * Real.cos t - 1 / 2])
      ![-Real.sin t, 0, Real.cos t + (-Real.sin t * Real.cos t + Real.cos t * -Real.sin t)] t :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      exacts [Real.hasDerivAt_cos t, hasDerivAt_const t (0 : ℝ),
        ((Real.hasDerivAt_sin t).add ((Real.hasDerivAt_cos t).mul
          (Real.hasDerivAt_cos t))).sub_const _]
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    hd).add_const a

/-- The field along the hump that turns once about it is nowhere tangent to the hump, translated
by any vector: where the field lies in the plane of the hump it is the normal of the hump there. -/
theorem hump_turnFrame_ne (a : EuclideanSpace ℝ (Fin 3)) (t c : ℝ) :
    (Circle.exp t : ℂ).re • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
      (Circle.exp t : ℂ).im • (!₂[(Circle.exp t : ℂ).re * (1 - 2 * (Circle.exp t : ℂ).im), 0,
        (Circle.exp t : ℂ).im] : EuclideanSpace ℝ (Fin 3)) ≠
      c • deriv (fun t : ℝ => hump (Circle.exp t) + a) t := by
  intro h
  rw [(hasDerivAt_hump_add a t).deriv, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp at h1 h2
  rw [h1] at h2
  have h3 := Real.sin_sq_add_cos_sq t
  rw [h1] at h3
  simp at h2
  nlinarith

end ParametrizedKnot
