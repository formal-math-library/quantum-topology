/-
The end operator of a linear flow that does not commute with its derivative.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.Lemmas.Manifold3.RadialForm

/-!
# The end operator of a shearing flow

On three-space with the standard contact form the linear maps `B t` with
`B t (x, y, z) = ((1 + t ^ 2) x + t y, y, z)` do not commute with their derivatives.  In the frame
of the horizontal axes the potential at time one is `-i B' B⁻¹`, which takes `1 + i` to `-i`;
the product in the other order would take it to `-3 i / 2`.

## Main statements

* `GaugeAnalysis.ShearFlow.endOperator_shear`: the value of the end operator.
-/

open scoped Manifold ContDiff
open Manifold3.RadialForm EmbeddedContact

noncomputable section

namespace GaugeAnalysis.ShearFlow

open FarFloer.Taubes

/-- The linear map `(x, y, z) ↦ ((1 + t ^ 2) x + t y, y, z)`. -/
def shear (t : ℝ) : Space3 →L[ℝ] Space3 :=
  ContinuousLinearMap.id ℝ Space3 +
    ((t ^ 2) • (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ) +
      t • (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ)).smulRight (!₂[1, 0, 0] : Space3)

/-- The quarter turn of the horizontal plane. -/
def turn : Space3 →L[ℝ] Space3 :=
  (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight (!₂[0, 1, 0] : Space3) -
    (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight (!₂[1, 0, 0] : Space3)

/-- The shear in the coordinates of the horizontal plane. -/
def planeShear (t : ℝ) : ℂ →L[ℝ] ℂ :=
  (((1 + t ^ 2) • Complex.reCLM + t • Complex.imCLM).smulRight (1 : ℂ)) +
    Complex.imCLM.smulRight Complex.I

theorem planeShear_apply (t : ℝ) (z : ℂ) :
    planeShear t z = ((1 + t ^ 2) * z.re + t * z.im : ℝ) + (z.im : ℂ) * Complex.I := by
  simp [planeShear, Complex.real_smul]

/-- The linearised flow in the frame of the horizontal axes is the plane shear. -/
theorem framedFlow_shear (t : ℝ) :
    framedFlow (radialForm (fun _ => 1) fun _ => 1) (fun _ => turn)
      (fun _ => (!₂[1, 0, 0] : Space3)) (fun s => shear s) 0 t = planeShear t := by
  have hd : ∀ p u v : Space3,
      Manifold.extDeriv (𝓡 3) (radialForm (fun _ => 1) fun _ => 1) p ![u, v] =
        2 * (u 0 * v 1 - u 1 * v 0) := fun p u v =>
    (extDeriv_radialForm p u v (hasDerivAt_const _ 1) (hasDerivAt_const _ 1)).trans (by simp)
  have hf : Manifold3.flowDifferential (fun s => (shear s : Space3 → Space3)) t 0 = shear t := by
    show mfderiv (𝓡 3) (𝓡 3) (shear t) (0 : Space3) = _
    rw [mfderiv_eq_fderiv]
    exact (shear t).fderiv
  refine ContinuousLinearMap.ext fun z => ?_
  let D : Space3 [⋀^Fin 2]→L[ℝ] ℝ :=
    Manifold.extDeriv (𝓡 3) (radialForm (fun _ => 1) fun _ => 1) (shear t (0 : Space3))
  have hD : ∀ u v : Space3, D ![u, v] = 2 * (u 0 * v 1 - u 1 * v 0) := hd _
  have h1 : ∀ u w : Space3, D.toContinuousLinearMap ![u, 0] 1 w = D ![u, w] := fun u w => by
    show D (Function.update ![u, 0] 1 w) = _
    congr 1
    funext i
    fin_cases i <;> simp
  let a : Space3 := !₂[1, 0, 0]
  let b : Space3 := turn a
  let w : Space3 := shear t (z.re • a + z.im • b)
  unfold framedFlow
  rw [hf]
  show ((-(D ![a, b])⁻¹ • D.toContinuousLinearMap ![b, 0] 1).smulRight (1 : ℂ) +
      ((D ![a, b])⁻¹ • D.toContinuousLinearMap ![a, 0] 1).smulRight Complex.I) w = planeShear t z
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, h1, hD]
  rw [planeShear_apply]
  apply Complex.ext <;> simp [shear, turn, a, b, w] <;> ring

/-- **The order in `Φ' Φ⁻¹`**: at time one the end operator of the shear takes `1 + i` to `-i`. -/
theorem endOperator_shear :
    endOperator (radialForm (fun _ => 1) fun _ => 1) (fun _ => turn)
      (fun _ => (!₂[1, 0, 0] : Space3)) (fun s => shear s) (0 : Space3) 1
      (fun _ _ => 1 + Complex.I) 0 1 = -Complex.I := by
  have hinv : (planeShear 1).inverse (1 + Complex.I) = Complex.I := by
    let G : ℂ →L[ℝ] ℂ := (((1 / 2 : ℝ) • (Complex.reCLM - Complex.imCLM)).smulRight (1 : ℂ)) +
      Complex.imCLM.smulRight Complex.I
    have h : (planeShear 1).inverse = G := ContinuousLinearMap.inverse_eq
      (by ext z; apply Complex.ext <;> simp [planeShear, G]; ring)
      (by ext z; apply Complex.ext <;> simp [planeShear, G]; ring)
    rw [h]
    apply Complex.ext <;> simp [G]
  have hd : HasDerivAt planeShear
      ((2 : ℝ) • Complex.reCLM.smulRight (1 : ℂ) + Complex.imCLM.smulRight (1 : ℂ)) 1 := by
    have e : planeShear = fun t : ℝ => (1 + t ^ 2) • Complex.reCLM.smulRight (1 : ℂ) +
        t • Complex.imCLM.smulRight (1 : ℂ) + Complex.imCLM.smulRight Complex.I :=
        funext fun t => by
      ext z
      simp [planeShear, Complex.real_smul]
    rw [e]
    have h := ((((hasDerivAt_pow 2 (1 : ℝ)).const_add 1).smul_const
      (Complex.reCLM.smulRight (1 : ℂ))).add
        ((hasDerivAt_id (1 : ℝ)).smul_const (Complex.imCLM.smulRight (1 : ℂ)))).add_const
          (Complex.imCLM.smulRight Complex.I)
    simpa using h
  simp only [endOperator, cylinderOperator, switchedPotential, asymptoticPotential, one_mul,
    framedFlow_shear, deriv_const, Real.smoothTransition.zero_of_nonpos (le_of_eq neg_zero)]
  rw [hd.deriv]
  simp [mulI, hinv]

end GaugeAnalysis.ShearFlow

end
