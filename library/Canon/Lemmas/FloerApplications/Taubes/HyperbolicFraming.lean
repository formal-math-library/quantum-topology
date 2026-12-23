/-
The framing of the simple cover of a positive hyperbolic orbit.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Adapted
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Generator
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Orbit
import Canon.Lemmas.FloerApplications.Taubes.HyperbolicEquation

/-!
# The end at the circle of the hyperboloid

The circle is the only closed orbit of the hyperboloid form.  In the radial frame of area one its
linearised flow is `v ↦ v cosh t + i v̄ sinh t`, so the potential of the simple cover is
`v ↦ 2π v̄`, with complex linear part zero.  The operator of the end is onto with a kernel of one
dimension, and the real part at the origin frames it.

## Main definitions and results

* `FarFloer.Taubes.Hyperbolic.radialField`, `FarFloer.Taubes.Hyperbolic.isFrame_radialField`: the
  frame.
* `FarFloer.Taubes.Hyperbolic.endOperator_circle`: the operator of the end.
* `FarFloer.Taubes.Hyperbolic.framingBorder`, `FarFloer.Taubes.Hyperbolic.isFraming_circle`: its
  framing.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold3 Manifold3.RadialForm EmbeddedContact EmbeddedContact.Hyperboloid
open SingularInstanton (Border)

noncomputable section

namespace FarFloer.Taubes.Hyperbolic

/-- The radial field of area one: the turned vertical vector, over `√2`. -/
def radialField (p : Space3) : Space3 :=
  (Real.sqrt 2)⁻¹ • adaptedTurn p !₂[0, 0, 1]

theorem contDiff_radialField : ContDiff ℝ ∞ radialField :=
  (contDiff_adaptedTurn _).const_smul _

theorem form_radialField (p : Space3) : form p (fun _ => radialField p) = 0 := by
  have h := form_adaptedTurn p !₂[0, 0, 1]
  rw [form_eq] at h ⊢
  simp only [radialField, PiLp.smul_apply, smul_eq_mul]
  linear_combination (Real.sqrt 2)⁻¹ * h

theorem radialField_circle (a : ℝ) :
    radialField (circle a) = encode a ((Real.sqrt 2)⁻¹ : ℝ) := by
  have e : (!₂[0, 0, 1] : Space3) = encode a (-Complex.I) := by
    ext i
    fin_cases i <;> simp [encode, frameVector]
  rw [radialField, adaptedTurn_eq_turn (by simp [circle]), e, turn_encode]
  generalize (Real.sqrt 2)⁻¹ = c
  ext i
  fin_cases i <;> simp [encode, frameVector]

theorem radialField_ne_zero (p : Space3) (h1 : radiusSq p = 1) (h2 : p 2 = 0) :
    radialField p ≠ 0 := by
  set z : ℂ := ⟨p 0, p 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
    simp only [radiusSq] at h1
    linarith
  have hp : p = circle z.arg := by
    rw [← point_exp, show Complex.exp (z.arg * Complex.I) = z by
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I z]
    ext i
    fin_cases i <;> simp [point_apply, z, h2]
  rw [hp, radialField_circle]
  intro h
  have h0 := congrArg (fun v : Space3 =>
    Real.cos z.arg * v 0 + Real.sin z.arg * v 1) h
  simp [encode, frameVector] at h0
  nlinarith [Real.cos_sq_add_sin_sq z.arg, Real.sqrt_pos.2 (zero_lt_two' ℝ)]

theorem coord_radialField (a : ℝ) :
    coord radialField (Complex.exp (a * Complex.I)) = ((Real.sqrt 2)⁻¹ : ℝ) := by
  have hone := Real.cos_sq_add_sin_sq a
  rw [coord, point_exp, radialField_circle]
  generalize (Real.sqrt 2)⁻¹ = c
  apply Complex.ext
  · simp [encode, frameVector, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination c * hone
  · simp [encode, frameVector]

theorem reebOrbits_eq : Manifold3.reebOrbits form = {range circle} := by
  ext C
  refine ⟨fun ⟨γ, T, h, hC⟩ => hC ▸ range_eq_circle_of_isReebOrbit h, fun h => ?_⟩
  exact ⟨circle, 2 * Real.pi, isReebOrbit_circle, h.symm⟩

/-- The radial field is a section of the contact planes of area one on the circle. -/
theorem isFrame_radialField :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun p => (⟨p, radialField p⟩ : TangentBundle (𝓡 3) Space3)) ∧
      (∀ p, form p (fun _ => radialField p) = 0) ∧
      ∀ p ∈ range circle, Manifold.extDeriv (𝓡 3) form p
        ![radialField p, adaptedStructure p (radialField p)] = 1 := by
  refine ⟨DiscPlane.contMDiff_section contDiff_radialField, form_radialField, ?_⟩
  rintro _ ⟨a, rfl⟩
  show Manifold.extDeriv (𝓡 3) form (circle a)
    ![radialField (circle a), adaptedTurn (circle a) (radialField (circle a))] = 1
  rw [adaptedTurn_eq_turn (by simp [circle]), radialField_circle, turn_encode, extDeriv_encode,
    cross_eq]
  generalize hc : (Real.sqrt 2)⁻¹ = c
  simp
  rw [← hc, ← mul_inv, Real.mul_self_sqrt zero_le_two]
  norm_num

/-- The linearised flow of the circle in the radial frame. -/
theorem framedFlow_radialField (t : ℝ) :
    framedFlow form adaptedStructure radialField flow (circle 0) t = linearised 1 1 t := by
  have e : framedFlow form adaptedStructure radialField flow (circle 0) t =
      framedFlow form structureMap radialField flow (circle 0) t := by
    have h : ∀ q : Space3, q 2 = 0 → ∀ v : Space3,
        (show Space3 from adaptedStructure q v) = (show Space3 from structureMap q v) :=
      fun q hq v => adaptedTurn_eq_turn hq v
    unfold framedFlow
    simp only [h (circle 0) (by simp [circle]), h (flow t (circle 0))
      (by rw [flow_circle]; simp [circle])]
  rw [e, framedFlow_circle form_radialField radialField_ne_zero, coord_radialField,
    coord_radialField]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [linearised_apply, linearised_apply, map_mul, Complex.conj_ofReal]
  have : ((Real.sqrt 2)⁻¹ : ℝ) ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 (zero_lt_two' ℝ))).ne'
  have h' : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 this
  field_simp

/-- The potential of the simple cover in the radial frame. -/
theorem asymptoticPotential_circle (t : ℝ) :
    asymptoticPotential form adaptedStructure radialField flow (circle 0) (2 * Real.pi) t =
      (2 * Real.pi) • Complex.conjCLE.toContinuousLinearMap := by
  let D : ℝ → ℂ →L[ℝ] ℂ := fun r =>
    (Real.sinh r : ℂ) • ContinuousLinearMap.id ℝ ℂ +
      (Complex.I * (Real.cosh r : ℂ)) • Complex.conjCLE.toContinuousLinearMap
  have hd : ∀ r, HasDerivAt (fun r => linearised 1 1 r) (D r) r := fun r => by
    have h1 := (Real.hasDerivAt_cosh r).ofReal_comp.smul_const (ContinuousLinearMap.id ℝ ℂ)
    have h2 := ((Real.hasDerivAt_sinh r).ofReal_comp.const_mul Complex.I).smul_const
      Complex.conjCLE.toContinuousLinearMap
    exact (h1.add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => by simp [linearised])
  have hsq : ∀ r, (Real.cosh r : ℂ) ^ 2 - (Real.sinh r : ℂ) ^ 2 = 1 := fun r => by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq r
  have hinv : ∀ r, (linearised 1 1 r).inverse = linearised 1 1 (-r) := fun r => by
    have h : ∀ r, (linearised 1 1 r).comp (linearised 1 1 (-r)) = ContinuousLinearMap.id ℝ ℂ :=
      fun r => ContinuousLinearMap.ext fun v => by
        rw [ContinuousLinearMap.comp_apply, linearised_apply, linearised_apply, Real.cosh_neg,
          Real.sinh_neg]
        simp only [one_mul, div_one, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
          Complex.conj_conj, ContinuousLinearMap.id_apply, Complex.ofReal_neg, map_neg]
        linear_combination v * hsq r + (Real.sinh r : ℂ) ^ 2 * v * Complex.I_mul_I
    exact ContinuousLinearMap.inverse_eq (h r) (by simpa using h (-r))
  have hτ : HasDerivAt (fun t' => linearised 1 1 (2 * Real.pi * t'))
      ((2 * Real.pi) • D (2 * Real.pi * t)) t :=
    (hd (2 * Real.pi * t)).scomp t (by simpa using (hasDerivAt_id t).const_mul (2 * Real.pi))
  unfold asymptoticPotential
  rw [funext fun t' => framedFlow_radialField (2 * Real.pi * t'), hτ.deriv, framedFlow_radialField,
    hinv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [neg_apply, ContinuousLinearMap.comp_apply, smul_apply, linearised_apply, mulI]
  simp [D, -Complex.ofReal_cosh, -Complex.ofReal_sinh]
  linear_combination (-(2 * (Real.pi : ℂ)) * conj v) *
      ((Real.cosh (2 * Real.pi * t) : ℂ) ^ 2 - (Real.sinh (2 * Real.pi * t) : ℂ) ^ 2) *
        Complex.I_mul_I +
    2 * (Real.pi : ℂ) * conj v * hsq (2 * Real.pi * t) -
    2 * (Real.pi : ℂ) * Complex.I * (Real.sinh (2 * Real.pi * t) : ℂ) *
      (Real.cosh (2 * Real.pi * t) : ℂ) * v * Complex.I_mul_I

/-- The operator of the end at the simple cover of the circle. -/
theorem endOperator_circle :
    endOperator form adaptedStructure radialField flow (circle 0) (2 * Real.pi) =
      cylinderOperator potential := by
  refine congrArg cylinderOperator (funext₂ fun s t => ContinuousLinearMap.ext fun v => ?_)
  simp only [switchedPotential, asymptoticPotential_circle, potential_apply, add_apply, smul_apply]
  simp [complexPart, mulI, step]
  linear_combination (Real.smoothTransition (-s) : ℂ) * (Real.pi : ℂ) * conj v * Complex.I_mul_I

/-- The border of one equation: the real part at the origin. -/
def framingBorder : Border CylinderField CylinderField :=
  ⟨0, 1, Fin.elim0, fun f _ => (f 0 0).re, 0⟩

theorem isFraming_framingBorder :
    framingBorder.IsFraming (cylinderOperator potential) cylinderFields cylinderFields
      cylinderForms := by
  refine ⟨fun j => j.elim0, fun i => ⟨0, 0, Complex.reCLM, rfl⟩, fun u _ v _ => funext fun i => rfl,
    fun c u _ => funext fun i => by
      show (c • u 0 0).re = c * (u 0 0).re
      simp, fun f hf y => ?_⟩
  let i₀ : Fin framingBorder.n := (0 : Fin 1)
  obtain ⟨u, hu, huniq⟩ := existsUnique_of_re hf (y i₀)
  have e : ∀ x : CylinderField × (Fin framingBorder.m → ℝ),
      Border.extend (cylinderOperator potential) framingBorder.ψ framingBorder.Q framingBorder.M x =
        (f, y) ↔ cylinderOperator potential x.1 = f ∧ (x.1 0 0).re = y i₀ := fun x => by
    have h0 : ∑ j, x.2 j • framingBorder.ψ j = 0 := Finset.sum_eq_zero fun j _ => j.elim0
    have h1 : framingBorder.M.mulVec x.2 = 0 := funext fun i => by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ => j.elim0
    simp only [Border.extend, h0, h1, add_zero, Prod.mk.injEq]
    refine and_congr_right fun _ => ⟨fun h => congrFun h i₀, fun h => funext fun i => ?_⟩
    obtain rfl : i = i₀ := Subsingleton.elim (α := Fin 1) i i₀
    exact h
  refine ⟨(u, Fin.elim0), ⟨hu.1, (e _).2 hu.2⟩, fun x hx => Prod.ext ?_ (funext fun j => j.elim0)⟩
  exact huniq x.1 ⟨hx.1, (e x).1 hx.2⟩

/-- The real part at the origin frames the operator of the simple cover of the circle. -/
theorem isFraming_circle {φ : ℝ → Space3 → Space3} (hφ : IsReebFlow form φ) :
    framingBorder.IsFraming (endOperator form adaptedStructure radialField φ (circle 0)
      ((1 : ℕ) * (2 * Real.pi))) cylinderFields cylinderFields cylinderForms := by
  rw [eq_flow hφ, Nat.cast_one, one_mul, endOperator_circle]
  exact isFraming_framingBorder

end FarFloer.Taubes.Hyperbolic

end
