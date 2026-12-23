import Canon.Lemmas.FurtherNotions.WeilPetersson.HarmonicVelocity
import Canon.Lemmas.FurtherNotions.WeilPetersson.Killing
import Canon.Lemmas.Teichmuller.Penner.RegionSign
import Canon.Lemmas.Teichmuller.Penner.WPHyperbolic

/-!
# Periods of quadratic differentials

The period of a quadratic differential `φ` along a translation `γ` of the upper half-plane is the
integral of `φ(z) ξ(z) dz` from a point to its image, where `ξ` is the velocity of the translations
along the axis of `γ`.  For a quadratic differential invariant under `γ` it does not depend on the
point.

## Main results

* `FurtherNotions.WeilPetersson.period_eq_sub`: any point and any primitive may be taken.
* `FurtherNotions.WeilPetersson.period_eq_integral`: the period in a coordinate in which the axis is the
  imaginary axis.
* `FurtherNotions.WeilPetersson.isDual_of_period`: quadratic differentials are dual to the velocities
  that change the lengths of the closed geodesics by the real parts of their periods.
-/

open Complex UpperHalfPlane Teichmuller Teichmuller.Penner
open scoped MatrixGroups ModularForm

noncomputable section

namespace FurtherNotions.WeilPetersson

/-- The period of the quadratic differential `φ` along the translation `γ`: the integral of `φ`
times the velocity of the translations along the axis, over the segment from `i` to its image. -/
def period (γ : SL(2, ℝ)) (φ : ℍ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, φ (ofComplex (Complex.I + t * ((γ • UpperHalfPlane.I : ℍ) - Complex.I))) *
    killing (axisMat γ) (Complex.I + t * ((γ • UpperHalfPlane.I : ℍ) - Complex.I)) *
      ((γ • UpperHalfPlane.I : ℍ) - Complex.I)

variable {φ ψ : ℍ → ℂ} {γ : SL(2, ℝ)} {F : ℂ → ℂ}

/-- The period is homogeneous. -/
theorem period_smul (γ : SL(2, ℝ)) (c : ℂ) (φ : ℍ → ℂ) : period γ (c • φ) = c * period γ φ := by
  rw [period, period, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The integrand has a primitive. -/
theorem IsPotential.exists_primitive {P : ℍ → Fin 3 → ℂ} (hP : IsPotential φ P)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ F : ℂ → ℂ, ∀ z : ℍ, HasDerivAt F (φ z * killing A z) z := by
  refine ⟨fun w => P (ofComplex w) 2 * (-A 1 0 : ℂ) +
    P (ofComplex w) 1 * (-(A 0 0 - A 1 1) / 2 : ℂ) + P (ofComplex w) 0 * (A 0 1 : ℂ), fun z => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hP.hasDerivAt z
  refine (((h2.mul_const _).add (h1.mul_const _)).add (h0.mul_const _)).congr_deriv ?_
  rw [killing]
  ring

/-- The points of the segment from `i` to a point of the upper half-plane. -/
theorem segment_im_pos (w : ℍ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < (Complex.I + t * ((w : ℂ) - Complex.I)).im := by
  have h : (Complex.I + t * ((w : ℂ) - Complex.I)).im = (1 - t) + t * w.im := by
    simp
    ring
  rw [h]
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0]
    norm_num
  · nlinarith [ht.2, mul_pos h0 w.im_pos]

/-- The period is additive. -/
theorem period_add (hφ : Continuous φ) (hψ : Continuous ψ) :
    period γ (φ + ψ) = period γ φ + period γ ψ := by
  have h : ∀ f : ℍ → ℂ, Continuous f → IntervalIntegrable (fun t : ℝ =>
      f (ofComplex (Complex.I + t * ((γ • UpperHalfPlane.I : ℍ) - Complex.I))) *
        killing (axisMat γ) (Complex.I + t * ((γ • UpperHalfPlane.I : ℍ) - Complex.I)) *
          ((γ • UpperHalfPlane.I : ℍ) - Complex.I)) MeasureTheory.volume 0 1 := fun f hf => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    let q : ℝ → ℂ := fun t => Complex.I + t * ((γ • UpperHalfPlane.I : ℍ) - Complex.I)
    have hq : Continuous q := by fun_prop
    have hk : Continuous (killing (axisMat γ)) := by
      unfold killing
      fun_prop
    have hf' : ContinuousOn (fun t => f (ofComplex (q t))) (Set.Icc 0 1) := fun t ht => by
      have h1 : ContinuousAt ofComplex (q t) :=
        (contMDiffAt_ofComplex (n := 0) (segment_im_pos _ ht)).continuousAt
      exact (hf.continuousAt.comp (h1.comp (f := q) hq.continuousAt)).continuousWithinAt
    exact (hf'.mul (hk.comp hq).continuousOn).mul continuousOn_const
  rw [period, period, period, ← intervalIntegral.integral_add (h φ hφ) (h ψ hψ)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Pi.add_apply]
  ring

/-- The period as a difference of values of a primitive. -/
theorem period_eq_sub_I (hF : ∀ z : ℍ, HasDerivAt F (φ z * killing (axisMat γ) z) z) :
    period γ φ = F (γ • UpperHalfPlane.I : ℍ) - F Complex.I := by
  set w : ℍ := γ • UpperHalfPlane.I with hw
  have hpath : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.I + t * ((w : ℂ) - Complex.I))
      ((w : ℂ) - Complex.I) t := fun t => by
    simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const ((w : ℂ) - Complex.I)).const_add
      Complex.I
  have hd : DifferentiableOn ℂ F {z | 0 < z.im} := fun z hz =>
    (hF ⟨z, hz⟩).differentiableAt.differentiableWithinAt
  have hc : ContinuousOn (fun t : ℝ => deriv F (Complex.I + t * ((w : ℂ) - Complex.I)) *
      ((w : ℂ) - Complex.I)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine ((hd.deriv isOpen_upperHalfPlaneSet).continuousOn.comp ?_
      fun t ht => segment_im_pos w ht).mul continuousOn_const
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun t : ℝ => F (Complex.I + t * ((w : ℂ) - Complex.I))) (fun t ht => ?_)
    hc.intervalIntegrable
  · have e0 : Complex.I + ((0 : ℝ) : ℂ) * ((w : ℂ) - Complex.I) = Complex.I := by simp
    have e1 : Complex.I + ((1 : ℝ) : ℂ) * ((w : ℂ) - Complex.I) = w := by simp
    simp only [e0, e1] at h
    rw [← h, period]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h1 := (hF ⟨_, segment_im_pos w ht⟩).deriv
    simp only [← hw]
    rw [h1, ofComplex_apply_of_im_pos (segment_im_pos w ht)]
  · rw [Set.uIcc_of_le zero_le_one] at ht
    have h1 := (hF ⟨_, segment_im_pos w ht⟩)
    rw [← h1.deriv] at h1
    exact h1.comp t (hpath t)

/-- The generator of the translations along the axis commutes with the translation. -/
theorem conj_axisMat (γ : SL(2, ℝ)) :
    (γ * axisMat γ * (γ⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = axisMat γ := by
  rw [Matrix.SpecialLinearGroup.coe_inv, ← axisMat_conj γ.det_coe, Matrix.mul_assoc,
    Matrix.mul_adjugate, γ.det_coe, one_smul, Matrix.mul_one]

/-- A primitive in the coordinate of `m`. -/
theorem hasDerivAt_comp_smul {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hF : ∀ z : ℍ, HasDerivAt F (φ z * killing A z) z) (m : SL(2, ℝ))
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : A = m * B * (m⁻¹ : SL(2, ℝ))) (z : ℍ) :
    HasDerivAt (fun w => F (m • ofComplex w : ℍ))
      ((φ ∣[(4 : ℤ)] (m : GL (Fin 2) ℝ)) z * killing B z) z := by
  have h0 := denom_ne_zero (m : GL (Fin 2) ℝ) z
  have hm := (hasStrictDerivAt_smul (g := (m : GL (Fin 2) ℝ)) (by simp) z).hasDerivAt
  have h1 : (m : GL (Fin 2) ℝ).val.det = 1 := m.det_coe
  rw [h1, ofReal_one] at hm
  have hz : ((m • z : ℍ) : ℂ) = (m • ofComplex (z : ℂ) : ℍ) := by rw [ofComplex_apply]
  refine ((hF (m • z)).comp_of_eq (z : ℂ) hm hz).congr_deriv ?_
  have h2 := killing_conj m B z
  rw [← hB] at h2
  rw [h2, slash_coe_apply]
  field_simp

/-- **The period** of an invariant quadratic differential does not depend on the point. -/
theorem period_eq_sub (hγ : φ ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ) = φ)
    (hF : ∀ z : ℍ, HasDerivAt F (φ z * killing (axisMat γ) z) z) (z : ℍ) :
    period γ φ = F (γ • z : ℍ) - F z := by
  have h : ∀ w : ℍ, HasDerivAt (fun w => F (γ • ofComplex w : ℍ) - F w) 0 w := fun w => by
    have h1 := hasDerivAt_comp_smul hF γ (conj_axisMat γ).symm w
    rw [hγ] at h1
    exact (h1.sub (hF w)).congr_deriv (sub_self _)
  have h1 := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun w hw => (h ⟨w, hw⟩).differentiableAt.differentiableWithinAt)
    (fun w hw => (h ⟨w, hw⟩).deriv) z.im_pos UpperHalfPlane.I.im_pos
  simp only [ofComplex_apply] at h1
  rw [h1, period_eq_sub_I hF]
  rfl

/-- The generator of the translations along the imaginary axis. -/
theorem axisMat_dil {L : ℝ} (hL : 0 < L) : axisMat (dil (L / 2)) = dilation := by
  have hs : Real.sinh (L / 2) ≠ 0 := (Real.sinh_pos_iff.2 (by linarith)).ne'
  have e0 := Real.cosh_add_sinh (L / 2)
  have e1 := Real.cosh_sub_sinh (L / 2)
  have htr : (dil (L / 2) 0 0 + dil (L / 2) 1 1 : ℝ) = 2 * Real.cosh (L / 2) := by
    change Real.exp (L / 2) + Real.exp (-(L / 2)) = _
    linarith
  rw [axisMat_eq_axisGen hL htr, axisGen, dilation, dil_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · field_simp
  · field_simp
    linarith

/-- The generator of a translation along the image of the imaginary axis. -/
theorem axisMat_eq_of_smul {m : SL(2, ℝ)} {L : ℝ} (hL : 0 < L)
    (h : ∀ w : ℍ, γ • m • w = m • dil (L / 2) • w) :
    axisMat γ = m * dilation * (m⁻¹ : SL(2, ℝ)) := by
  have h1 : ∀ w : ℍ, γ • w = (m * dil (L / 2) * m⁻¹) • w := fun w => by
    rw [mul_smul, mul_smul, ← h, smul_inv_smul]
  have h2 : axisMat γ = axisMat (m * dil (L / 2) * m⁻¹ : SL(2, ℝ)) := by
    rcases eq_or_eq_neg_of_forall_smul h1 with h2 | h2
    · rw [h2]
    · rw [h2, Matrix.SpecialLinearGroup.coe_neg, axisMat_neg]
  rw [h2, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, axisMat_conj m.det_coe, axisMat_dil hL]

/-- **The period in the coordinate of an axis**: the integral along the ray through `z`. -/
theorem period_eq_integral {m : SL(2, ℝ)} {L : ℝ} (hL : 0 < L)
    (h : ∀ w : ℍ, γ • m • w = m • dil (L / 2) • w)
    (hφ : DifferentiableOn ℂ (φ ∘ ofComplex) {z | 0 < z.im})
    (hγ : φ ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ) = φ) (z : ℍ) :
    period γ φ = ∫ s in (0 : ℝ)..L, (φ ∣[(4 : ℤ)] (m : GL (Fin 2) ℝ))
      ((⟨Real.exp s, Real.exp_pos s⟩ : {r : ℝ // 0 < r}) • z) * (Real.exp s * z) ^ 2 := by
  obtain ⟨P, hP⟩ := exists_isPotential hφ
  obtain ⟨F, hF⟩ := hP.exists_primitive (axisMat γ)
  let ζ : ℝ → ℍ := fun s => (⟨Real.exp s, Real.exp_pos s⟩ : {r : ℝ // 0 < r}) • z
  have hζ : ∀ s, (ζ s : ℂ) = Real.exp s * z := fun s => by simp [ζ]
  have hd : ∀ s, HasDerivAt (fun s => F (m • ζ s : ℍ))
      ((φ ∣[(4 : ℤ)] (m : GL (Fin 2) ℝ)) (ζ s) * (Real.exp s * z) ^ 2) s := fun s => by
    have h1 : HasDerivAt (fun s => (ζ s : ℂ)) (Real.exp s * z) s := by
      rw [funext hζ]
      exact (Real.hasDerivAt_exp s).ofReal_comp.mul_const (z : ℂ)
    have h2 := (hasDerivAt_comp_smul hF m (axisMat_eq_of_smul hL h) (ζ s)).comp_of_eq s h1 rfl
    simp only [Function.comp_def, ofComplex_apply] at h2
    refine h2.congr_deriv ?_
    rw [killing, hζ]
    simp [dilation]
    ring
  have hcont : Continuous fun s =>
      (φ ∣[(4 : ℤ)] (m : GL (Fin 2) ℝ)) (ζ s) * (Real.exp s * z) ^ 2 := by
    have h1 : Continuous ζ := by
      rw [isEmbedding_coe.continuous_iff, Function.comp_def, funext hζ]
      fun_prop
    exact ((hP.slash m).continuous.comp h1).mul (by fun_prop)
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hcont.intervalIntegrable 0 L)
  have h0 : ζ 0 = z := UpperHalfPlane.ext (by rw [hζ]; simp)
  have h4 : ζ L = dil (L / 2) • z := UpperHalfPlane.ext (by
    rw [hζ, dil_smul_coe, mul_div_cancel₀ _ two_ne_zero])
  rw [h3, h0, h4, ← h, period_eq_sub hγ hF]

variable {S V : Type*} [TopologicalSpace S] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Duals of velocities**: a bounded quadratic differential `ψ` is dual to the velocity of `X`
when the lengths of the closed geodesics change by half the imaginary parts of its periods. -/
theorem isDual_of_period {X : V → FiniteAreaSpace S} {y v : V} {p : ℍ → S}
    (hp : ∃ hp : IsFiniteAreaUniformization p, FiniteAreaSpace.mk p hp = X y)
    {ψ : QuadraticDifferential p} {C : ℝ} (hC : ∀ z : ℍ, ‖ψ z‖ * z.im ^ 2 ≤ C)
    (hlen : ∀ (c : C(Circle, S)) (m : SL(2, ℝ)) (L : ℝ), 0 < L →
      (∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
        p (m • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • UpperHalfPlane.I)) →
      ∃ γ ∈ deckGroup p, (∀ w : ℍ, γ • m • w = m • dil (L / 2) • w) ∧
        HasDerivAt (fun t : ℝ => FiniteAreaSpace.lengthFunction c (X (y + t • v)))
          ((period γ ψ).im / 2) 0) :
    IsDual X y v p ψ := by
  refine isDual_of_hasDerivAt_length hp hC fun c m L hL h => ?_
  obtain ⟨γ, hγ, h1, h2⟩ := hlen c m L hL h
  rwa [period_eq_integral (φ := ψ) hL h1 (mdifferentiable_iff.1 ψ.holo')
    (SlashInvariantFormClass.slash_action_eq ψ _ (Subgroup.mem_map_of_mem _ hγ))
    UpperHalfPlane.I] at h2

end FurtherNotions.WeilPetersson
