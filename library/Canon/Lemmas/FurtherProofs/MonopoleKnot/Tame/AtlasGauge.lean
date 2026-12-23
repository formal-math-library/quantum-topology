/-
The integrals of a phase atlas under gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseAtlas

/-!
# The integrals of a phase atlas and gauge transformations

The integrals of a phase atlas depend linearly on the test functions.  A gauge transformation `g`
does not change those of the form and of the quotients of the factors, and multiplies the spinor by
the constant of `g`.

## Main results

* `FurtherProofs.MonopoleKnot.PhaseAtlas.total_add_smul`: linearity.
* `FurtherProofs.MonopoleKnot.PhaseAtlas.total_gaugeField`: gauge transformations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate Topology
open MeasureTheory Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The adjoint of the multiplication of spinors by a complex number. -/
theorem inner_spinorSMul_right (n : Fin 3 → ℝ) (z : ℂ) (ψ φ : ℍ[ℝ]) :
    ⟪ψ, spinorSMul n z φ⟫ = ⟪spinorSMul n (conj z) ψ, φ⟫ := by
  simp [Quaternion.inner_def, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The derivative along the frame of a sum with a multiple. -/
theorem frameDeriv_add_mul {f f' : Y → ℝ} {y : Y} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f y)
    (hf' : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f' y) (r : ℝ) (i : Fin 3) :
    frameDeriv e i (fun y => f y + r * f' y) y = frameDeriv e i f y + r * frameDeriv e i f' y := by
  have h := (r • ContinuousLinearMap.id ℝ ℝ).mdifferentiableAt.comp y hf'
  exact (frameDeriv_fun_add e i (g := fun y => r * f' y) hf h).trans
    (congrArg _ (frameDeriv_clm_apply e i (r • ContinuousLinearMap.id ℝ ℝ) hf'))

/-- The one-form of a map to the circle with a phase near a point. -/
theorem im_inv_mul_frameDeriv {g : Y → ℂ} {θ : Y → ℝ} {c : ℂ} {y : Y} (hc : c ≠ 0)
    (hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ) θ y)
    (h : g =ᶠ[𝓝 y] fun z => c * Complex.exp (θ z * Complex.I)) (i : Fin 3) :
    ((g y)⁻¹ * frameDeriv e i g y).im = frameDeriv e i θ y := by
  have h1 : HasDerivAt (fun t : ℝ => c * Complex.exp (t * Complex.I))
      (c * (Complex.exp (θ y * Complex.I) * Complex.I)) (θ y) := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := θ y)).mul_const Complex.I).cexp).const_mul c
  have h2 := ((h1.hasFDerivAt.hasMFDerivAt.comp y hθ.hasMFDerivAt).congr_of_eventuallyEq h).mfderiv
  have h3 : frameDeriv e i g y =
      (frameDeriv e i θ y : ℝ) • (c * (Complex.exp (θ y * Complex.I) * Complex.I)) :=
    congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℂ => L (e i y)) h2
  rw [h3, h.eq_of_nhds, Complex.real_smul]
  field_simp [Complex.exp_ne_zero]
  simp

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

namespace PhaseAtlas

variable (P : PhaseAtlas e)

/-- The quotient of two factors. -/
theorem factor_mul_inv (k l : Fin P.card) (a : Y → Fin 3 → ℝ) (y : Y) :
    P.factor k a y * (P.factor l a y)⁻¹ =
      Complex.exp (((P.phase k a y - P.phase l a y) / 2 : ℝ) * Complex.I) := by
  rw [factor, factor, ← Complex.exp_neg, ← Complex.exp_add]
  push_cast
  ring_nf

variable [CompactSpace Y] (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x} {x : MonopoleFloer.Field Y}

section Smooth

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {a : L → Y → Fin 3 → ℝ}

include he in
/-- The forms `a - d (A a)` of a smooth family. -/
theorem isSmoothFunctionFamily_sub_frameDeriv (k : Fin P.card) (ha : IsSmoothFunctionFamily a)
    (i : Fin 3) : IsSmoothFunctionFamily fun s y => a s y i - frameDeriv e i (P.phase k (a s)) y :=
  (ha.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)).sub
    (((P.isSmoothing_phase k).isSmoothFunctionFamily he ha).frameDeriv he i)

/-- The spinors multiplied by the factors of a smooth family. -/
theorem isSmoothFunctionFamily_spinorSMul
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (k : Fin P.card)
    (ha : IsSmoothFunctionFamily a) {Φ : L → Y → ℍ[ℝ]} (hΦ : IsSmoothFunctionFamily Φ) :
    IsSmoothFunctionFamily fun s y =>
      spinorSMul (direction he u y) (P.factor k (a s) y) (Φ s y) := by
  have hA := (P.isSmoothing_phase k).isSmoothFunctionFamily he ha
  simp only [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm, factor,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact (((Real.contDiff_cos.comp (contDiff_id.div_const 2)).contMDiff.comp hA).smul hΦ).sub
    (((Real.contDiff_sin.comp (contDiff_id.div_const 2)).contMDiff.comp hA).smul (contMDiff_bilin
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hΦ ((imQCLM.contMDiff.comp hn).comp contMDiff_snd)))

include he in
/-- The quotients of the factors of a smooth family. -/
theorem isSmoothFunctionFamily_factor_mul_inv (k l : Fin P.card) (ha : IsSmoothFunctionFamily a) :
    IsSmoothFunctionFamily fun s y => P.factor k (a s) y * (P.factor l (a s) y)⁻¹ := by
  simp only [factor_mul_inv]
  exact (((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const 2)).mul
    contDiff_const).cexp).contMDiff.comp (((P.isSmoothing_phase k).isSmoothFunctionFamily he ha).sub
      ((P.isSmoothing_phase l).isSmoothFunctionFamily he ha))

end Smooth

include he in
/-- The integral of the form is linear in the test function. -/
theorem form_add_smul (k : Fin P.card) {η η' : Y → Fin 3 → ℝ} (hη : Continuous η)
    (hη' : Continuous η') (r : ℝ) (hx : IsSmoothField x) :
    P.form k (fun y => η y + r • η' y) x = P.form k η x + r * P.form k η' x := by
  have hi : ∀ {η : Y → Fin 3 → ℝ}, Continuous η → Integrable (fun y => P.weight k y *
      ∑ i, η y i * (x.1 y i - frameDeriv e i (P.phase k x.1) y)) (frameVolume e) := fun hη =>
    integrable_frameVolume he ((P.contMDiff_weight k).continuous.mul (continuous_finsetSum _
      fun i _ => ((continuous_apply i).comp hη).mul ((P.isSmoothFunctionFamily_sub_frameDeriv he k
        (isSmoothFunctionFamily_const (P := ℝ) hx.1) i).contMDiff 0).continuous))
  rw [form, form, form, ← integral_const_mul, ← integral_add (hi hη) ((hi hη').const_mul r)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- The integral of the spinor is linear in the test function. -/
theorem spinor_add_smul (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (k : Fin P.card)
    {U U' : Y → ℍ[ℝ]} (hU : Continuous U) (hU' : Continuous U') (r : ℝ) (hx : IsSmoothField x) :
    P.spinor he u k (fun y => U y + r • U' y) x =
      P.spinor he u k U x + r * P.spinor he u k U' x := by
  have hi : ∀ {U : Y → ℍ[ℝ]}, Continuous U → Integrable (fun y => P.weight k y *
      ⟪U y, spinorSMul (direction he u y) (P.factor k x.1 y) (x.2 y)⟫) (frameVolume e) := fun hU =>
    integrable_frameVolume he ((P.contMDiff_weight k).continuous.mul (hU.inner
      ((P.isSmoothFunctionFamily_spinorSMul he hn k (isSmoothFunctionFamily_const (P := ℝ) hx.1)
        (isSmoothFunctionFamily_const hx.2)).contMDiff 0).continuous))
  rw [spinor, spinor, spinor, ← integral_const_mul, ← integral_add (hi hU) ((hi hU').const_mul r)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

include he in
/-- The integral of the quotient of two factors is linear in the test function. -/
theorem transition_add_smul (k l : Fin P.card) {b b' : Y → ℂ} (hb : Continuous b)
    (hb' : Continuous b') (r : ℝ) (hx : IsSmoothField x) :
    P.transition k l (fun y => b y + r • b' y) x =
      P.transition k l b x + r * P.transition k l b' x := by
  have hi : ∀ {b : Y → ℂ}, Continuous b → Integrable (fun y => P.weight k y * P.weight l y *
      (b y * (P.factor k x.1 y * (P.factor l x.1 y)⁻¹)).re) (frameVolume e) := fun hb =>
    integrable_frameVolume he (((P.contMDiff_weight k).continuous.mul
      (P.contMDiff_weight l).continuous).mul (Complex.continuous_re.comp (hb.mul
        ((P.isSmoothFunctionFamily_factor_mul_inv he k l (isSmoothFunctionFamily_const (P := ℝ)
          hx.1)).contMDiff 0).continuous)))
  rw [transition, transition, transition, ← integral_const_mul,
    ← integral_add (hi hb) ((hi hb').const_mul r)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [add_mul, Complex.add_re, smul_mul_assoc, Complex.smul_re, smul_eq_mul]
  ring

/-- **The integrals depend linearly on the test functions.** -/
theorem total_add_smul
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) {v v' : Y → P.Test} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v)
    (hv' : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v') (r : ℝ) (w : ℂ) (hx : IsSmoothField x) :
    P.total he u (fun y => v y + r • v' y) w x = P.total he u v w x + r * P.total he u v' w x := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have h1 : ∀ {v : Y → P.Test}, ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v → ∀ k,
      Continuous fun y => (v y).1 k := fun hv k =>
    (continuous_apply k).comp (continuous_fst.comp hv.continuous)
  have h2 : ∀ {v : Y → P.Test}, ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v → ∀ k,
      Continuous fun y => spinorSMul (direction he u y) w ((v y).2.1 k) := fun {v} hv k => by
    have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (v y).2.1 k := (ContinuousLinearMap.proj
      (R := ℝ) (φ := fun _ : Fin P.card => ℍ[ℝ]) k ∘L ContinuousLinearMap.fst ℝ _ _ ∘L
        ContinuousLinearMap.snd ℝ _ _).contMDiff.comp hv
    exact (contMDiff_spinorSMul hn contMDiff_const h).continuous
  have h3 : ∀ {v : Y → P.Test}, ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v → ∀ k l,
      Continuous fun y => (v y).2.2 k l := fun hv k l => (continuous_apply l).comp
    ((continuous_apply k).comp (continuous_snd.comp (continuous_snd.comp hv.continuous)))
  simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 := P.form_add_smul he k (h1 hv k) (h1 hv' k) r hx
  have e2 := P.spinor_add_smul he hn k (h2 hv k) (h2 hv' k) r hx
  have e3 := fun l => P.transition_add_smul he k l (h3 hv k l) (h3 hv' k l) r hx
  simp only [← spinorSMul_smul, ← spinorSMul_add] at e2
  calc _ = _ := congrArg₂ (· + ·) (congrArg₂ (· + ·) e1 e2) (Finset.sum_congr rfl fun l _ => e3 l)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

/-- **A gauge transformation multiplies the spinors by a constant.** -/
theorem total_gaugeField
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {c : ℂ}
    (hc : ∀ k, HasConstant e (P.weight k) (P.phase k) g c) (v : Y → P.Test) (w : ℂ)
    (hx : IsSmoothField x) :
    P.total he u v w (gaugeField he u g x) = P.total he u v (w * conj c) x := by
  have hn := fun y => direction_sq_add_sq_add_sq he u (hu.2 y)
  set b : Y → Fin 3 → ℝ := fun y i => ((g y)⁻¹ * frameDeriv e i g y).im
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b := contMDiff_pi_space.2 fun i =>
    Complex.imCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ)
      (inv_mem_gaugeGroup hg).1 (contMDiff_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he i) hg.1))
  have hg0 : ∀ y, g y ≠ 0 := fun y => norm_ne_zero_iff.1 (by simp [hg.2 y])
  have hA : ∀ k, P.phase k (gaugeField he u g x).1 =
      fun y => P.phase k x.1 y + -2 * P.phase k b y := fun k => by
    rw [← (P.isSmoothing_phase k).map_add_smul he hx.1 hb]
    refine congrArg (P.phase k) (funext fun y => funext fun i => ?_)
    simp only [gaugeField, Pi.add_apply, Pi.smul_apply, smul_eq_mul, b]
    ring
  have hgb : ∀ k y, P.weight k y ≠ 0 → g y = c * Complex.exp (P.phase k b y * Complex.I) := hc
  have hAb : ∀ k y, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (P.phase k b) y := fun k y =>
    ((P.isSmoothing_phase k).contMDiff he hb).mdifferentiableAt (by simp)
  have hR : ∀ k y, P.weight k y ≠ 0 → ∀ i, (gaugeField he u g x).1 y i -
      frameDeriv e i (P.phase k (gaugeField he u g x).1) y =
        x.1 y i - frameDeriv e i (P.phase k x.1) y := fun k y hy i => by
    have h1 : frameDeriv e i (P.phase k b) y = b y i := by
      refine (im_inv_mul_frameDeriv (left_ne_zero_of_mul (hgb k y hy ▸ hg0 y)) (hAb k y) ?_ i).symm
      filter_upwards [(P.contMDiff_weight k).continuous.continuousAt.eventually_ne hy] with z hz
      exact hgb k z hz
    rw [hA, frameDeriv_add_mul (((P.isSmoothing_phase k).contMDiff he hx.1).mdifferentiableAt
      (by simp)) (hAb k y), h1]
    simp only [gaugeField, b]
    ring
  have hF : ∀ k y, P.weight k y ≠ 0 →
      g y * P.factor k (gaugeField he u g x).1 y = c * P.factor k x.1 y := fun k y hy => by
    rw [hgb k y hy, factor, factor, hA, mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  refine Finset.sum_congr rfl fun k _ => congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_)
    (Finset.sum_congr rfl fun l _ => ?_)
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    rcases eq_or_ne (P.weight k y) 0 with hy | hy
    · simp [hy]
    · simp only [hR k y hy]
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    rcases eq_or_ne (P.weight k y) 0 with hy | hy
    · simp [hy]
    · have h1 : spinorSMul (direction he u y) (P.factor k (gaugeField he u g x).1 y)
          ((gaugeField he u g x).2 y) = spinorSMul (direction he u y) c
            (spinorSMul (direction he u y) (P.factor k x.1 y) (x.2 y)) := by
        rw [spinorSMul_spinorSMul (hn y), mul_comm, ← hF k y hy]
        exact spinorSMul_spinorSMul (hn y) _ _ _
      simp only [h1]
      rw [inner_spinorSMul_right, spinorSMul_spinorSMul (hn y)]
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    rcases eq_or_ne (P.weight k y * P.weight l y) 0 with hy | hy
    · simp [hy]
    · have h1 := hF k y (left_ne_zero_of_mul hy)
      have h2 := hF l y (right_ne_zero_of_mul hy)
      have hc0 : c ≠ 0 := left_ne_zero_of_mul (hgb k y (left_ne_zero_of_mul hy) ▸ hg0 y)
      have h4 : P.factor k (gaugeField he u g x).1 y * (P.factor l (gaugeField he u g x).1 y)⁻¹ =
          P.factor k x.1 y * (P.factor l x.1 y)⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← mul_div_mul_left _ _ (hg0 y), h1, h2,
          mul_div_mul_left _ _ hc0]
      simp only [h4]

end PhaseAtlas

end FurtherProofs.MonopoleKnot
