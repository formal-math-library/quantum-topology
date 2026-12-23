import Canon.Lemmas.FurtherNotions.WeilPetersson.Closeness
import Canon.Lemmas.FurtherNotions.WeilPetersson.Sheet

/-!
# Stokes' theorem on a hyperbolic surface of finite area

If the one-form `f dz` on the upper half-plane is invariant under the deck transformations of a
hyperbolic surface of finite area and bounded for the hyperbolic metric, together with its
derivative, then the integral of the derivative over the surface is zero.  The integral of the
derivative is compared with its mean over all discs of one radius; in each disc one integrates by
parts, and the boundary terms cancel by the symmetry of the discs.

## Main results

* `FurtherNotions.WeilPetersson.integral_swap_of_invariant`: integrals of invariant functions of two
  points.
* `FurtherNotions.WeilPetersson.integral_sheet_beltrami_eq_zero`: Stokes' theorem.
-/

open MeasureTheory UpperHalfPlane Teichmuller
open scoped MatrixGroups Topology ComplexConjugate ModularForm ENNReal

namespace FurtherNotions.WeilPetersson

section Invariant

variable {G X E : Type*} [Group G] [MulAction G X] [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  [SMulInvariantMeasure G X μ] [MeasurableConstSMul G X] [Countable G] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **Invariant functions of two points**: over a fundamental domain for one of the points and all
positions of the other, the integral does not depend on which point is in the domain. -/
theorem integral_swap_of_invariant {D : Set X} (hD : IsFundamentalDomain G D μ) {K : X → X → E}
    (hinv : ∀ (g : G) z w, K (g • z) (g • w) = K z w)
    (hint : Integrable (Function.uncurry K) ((μ.restrict D).prod μ)) :
    ∫ z in D, ∫ w, K z w ∂μ ∂μ = ∫ w in D, ∫ z, K z w ∂μ ∂μ := by
  have : SMulInvariantMeasure G (X × X) (μ.prod μ) := ⟨fun g s hs =>
    ((measurePreserving_smul g μ).prod (measurePreserving_smul g μ)).measure_preimage
      hs.nullMeasurableSet⟩
  have : MeasurableConstSMul G (X × X) := ⟨fun g =>
    ((measurable_const_smul g).comp measurable_fst).prodMk
      ((measurable_const_smul g).comp measurable_snd)⟩
  have h1 : IsFundamentalDomain G (Prod.fst ⁻¹' D) (μ.prod μ) :=
    hD.preimage_of_equiv Measure.quasiMeasurePreserving_fst Function.bijective_id fun g _ => rfl
  have h2 : IsFundamentalDomain G (Prod.snd ⁻¹' D) (μ.prod μ) :=
    hD.preimage_of_equiv Measure.quasiMeasurePreserving_snd Function.bijective_id fun g _ => rfl
  have e1 : (μ.restrict D).prod μ = (μ.prod μ).restrict (Prod.fst ⁻¹' D) := by
    rw [Measure.restrict_prod_eq_prod_univ, Set.prod_univ]
  have e2 : μ.prod (μ.restrict D) = (μ.prod μ).restrict (Prod.snd ⁻¹' D) := by
    have h := Measure.prod_restrict (μ := μ) (ν := μ) Set.univ D
    rwa [Measure.restrict_univ, Set.univ_prod] at h
  have hK : ∀ (g : G) (x : X × X), Function.uncurry K (g • x) = Function.uncurry K x :=
    fun g x => hinv g x.1 x.2
  have h3 := h1.setIntegral_eq h2 hK
  have h4 : Integrable (Function.uncurry K) (μ.prod (μ.restrict D)) := by
    rw [e2]
    rw [e1] at hint
    exact (h1.integrableOn_iff h2 hK).1 hint
  rw [← e1, ← e2, integral_prod _ hint, integral_prod_symm _ h4] at h3
  exact h3

end Invariant

/-- The nearness to a point is integrable. -/
theorem integrable_nearness (z : ℍ) : Integrable (nearness z) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_nearness
  refine ⟨(measurable_nearness z).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun w => by unfold nearness; positivity), h]
  exact hC.lt_top

/-- A continuous function of two points that is small when they are far from each other is
integrable when one of them moves in a set of finite area. -/
theorem integrable_of_le_nearness {K : ℍ → ℍ → ℂ} (hK : Continuous (Function.uncurry K)) {M : ℝ}
    (hM : ∀ z w, ‖K z w‖ ≤ M * nearness z w) {D : Set ℍ} (hD : volume D < ⊤) :
    Integrable (Function.uncurry K) ((volume.restrict D).prod volume) := by
  have := isFiniteMeasure_restrict.2 hD.ne
  obtain ⟨C, hC, h⟩ := exists_lintegral_nearness
  have h1 : Integrable (fun x : ℍ × ℍ => nearness x.1 x.2) ((volume.restrict D).prod volume) := by
    have hc : Continuous fun x : ℍ × ℍ => nearness x.1 x.2 := by
      unfold nearness
      fun_prop (disch := intro; positivity)
    have h0 : ∀ z, ∫ w, ‖nearness z w‖ = C.toReal := fun z => by
      rw [integral_norm_eq_lintegral_enorm (integrable_nearness z).1, ← h z]
      congr 1
      refine lintegral_congr fun w => ?_
      rw [Real.enorm_of_nonneg (by unfold nearness; positivity)]
    refine (integrable_prod_iff hc.aestronglyMeasurable).2
      ⟨.of_forall fun z => integrable_nearness z, ?_⟩
    simp only [h0]
    exact integrable_const _
  exact (h1.const_mul M).mono' hK.aestronglyMeasurable (.of_forall fun x => hM x.1 x.2)

variable {S : Type*} [TopologicalSpace S] {p : ℍ → S} {f : ℍ → ℂ}

/-- The derivative by `z̄` of a continuously differentiable function is continuous. -/
theorem continuous_beltrami (hf : ContDiffOn ℝ 1 (f ∘ ofComplex) {z | 0 < z.im}) :
    Continuous (beltrami f) := by
  have h := (hf.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet le_rfl).comp_continuous
    continuous_coe fun z => z.im_pos
  have h1 := h.clm_apply (continuous_const (y := (1 : ℂ)))
  have h2 := h.clm_apply (continuous_const (y := Complex.I))
  exact (h1.add (continuous_const.mul h2)).div_const 2

/-- The imaginary part of the image of a point. -/
theorem im_smul_mul_denom (g : SL(2, ℝ)) (z : ℍ) :
    ((g • z).im : ℂ) * (denom g z * conj (denom g z)) = z.im := by
  have h : (g • z).im = z.im / Complex.normSq (denom g z) := by
    simpa using! im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) z
  rw [Complex.mul_conj, h, ← Complex.ofReal_mul, div_mul_cancel₀]
  exact (Complex.normSq_pos.2 (denom_ne_zero _ z)).ne'

/-- The values of an invariant one-form. -/
theorem apply_smul_of_slash_eq {g : SL(2, ℝ)} (hg : f ∣[(2 : ℤ)] (g : GL (Fin 2) ℝ) = f) (z : ℍ) :
    f (g • z) = denom g z ^ 2 * f z := by
  have h := congrFun hg z
  rw [slash_coe_apply, zpow_neg, zpow_ofNat] at h
  rw [← h, mul_comm, inv_mul_cancel_right₀ (pow_ne_zero 2 (denom_ne_zero _ z))]

/-- The derivative of an invariant one-form is invariant. -/
theorem beltrami_smul_mul_im_sq (g : SL(2, ℝ))
    (hf : ContDiffOn ℝ 1 (f ∘ ofComplex) {z | 0 < z.im})
    (hg : f ∣[(2 : ℤ)] (g : GL (Fin 2) ℝ) = f) (z : ℍ) :
    beltrami f (g • z) * (g • z).im ^ 2 = beltrami f z * z.im ^ 2 := by
  have hd : ∀ z : ℍ, DifferentiableAt ℝ (f ∘ ofComplex) z := fun z =>
    (hf.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).differentiableAt one_ne_zero
  have h0 := denom_ne_zero (g : GL (Fin 2) ℝ) z
  have h1 : (fun z : ℍ => f (g • z)) = fun z : ℍ => denom g z ^ 2 * f z :=
    funext (apply_smul_of_slash_eq hg)
  have h2 : DifferentiableAt ℂ ((fun z : ℍ => denom g z ^ 2) ∘ ofComplex) z := by
    refine (hasDerivAt_denom_zpow (g : GL (Fin 2) ℝ) 2
      z).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact (zpow_ofNat _ 2).symm
  have h3 := beltrami_comp_smul g (hd (g • z))
  rw [h1, beltrami_mul (h2.restrictScalars ℝ) (hd z), beltrami_eq_zero h2, mul_zero, add_zero,
    eq_div_iff (pow_ne_zero 2 ((map_ne_zero _).2 h0))] at h3
  rw [← h3, ← im_smul_mul_denom g z]
  ring

/-- **Stokes' theorem** on a hyperbolic surface of finite area: the derivative of a bounded one-form
with a bounded derivative has the integral zero. -/
theorem integral_sheet_beltrami_eq_zero (hp : IsFiniteAreaUniformization p)
    (hf : ContDiffOn ℝ 1 (f ∘ ofComplex) {z | 0 < z.im})
    (hinv : ∀ g ∈ deckGroup p, f ∣[(2 : ℤ)] (g : GL (Fin 2) ℝ) = f) {C : ℝ}
    (hC : ∀ z : ℍ, ‖f z‖ * z.im ≤ C ∧ ‖beltrami f z‖ * z.im ^ 2 ≤ C) :
    ∫ z in sheet p, beltrami f z * z.im ^ 2 = 0 := by
  obtain ⟨Δ, hu⟩ := hp.1
  have hu' := isUniformization_deckGroup hu
  have := hu'.countable
  have : Countable (moebiusGroup (deckGroup p)) := (Set.countable_range _).to_subtype
  have hD := isFundamentalDomain hu' (sheet_spec hu).1 (sheet_spec hu).2
  have hfd : ∀ z : ℍ, DifferentiableAt ℝ (f ∘ ofComplex) z := fun z =>
    (hf.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).differentiableAt one_ne_zero
  have hfc : Continuous f := by
    have h := hf.continuousOn.comp_continuous continuous_coe fun z => z.im_pos
    exact h.congr fun z => comp_ofComplex f z
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) I.im_pos.le).trans (hC I).1
  -- the two functions of two points
  let b : ℍ → ℍ → ℂ := fun z w => beltrami (fun z => ((closeness z w ^ 2 : ℝ) : ℂ)) z
  let K₁ : ℍ → ℍ → ℂ := fun z w =>
    ((closeness z w ^ 2 : ℝ) : ℂ) * (beltrami f z * z.im ^ 2)
  let K₂ : ℍ → ℍ → ℂ := fun z w => b z w * (f z * z.im ^ 2)
  have hn : ∀ z w : ℍ, 0 ≤ nearness z w := fun z w => by
    unfold nearness
    positivity
  have hK₁ : ∀ z w, ‖K₁ z w‖ ≤ 8 * C * nearness z w := fun z w => by
    have h0 : 0 ≤ closeness z w := le_max_left _ _
    have h1 : closeness z w ≤ 1 := max_le zero_le_one (by linarith [Real.one_le_cosh (dist z w)])
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg z.im_pos.le, Real.norm_of_nonneg (sq_nonneg _)]
    calc closeness z w ^ 2 * (‖beltrami f z‖ * z.im ^ 2) ≤ (4 * nearness z w) * C := by
          refine mul_le_mul ?_ (hC z).2 (by positivity) (by linarith [hn z w])
          nlinarith [closeness_le z w]
      _ ≤ 8 * C * nearness z w := by nlinarith [mul_nonneg hC0 (hn z w)]
  have hK₂ : ∀ z w, ‖K₂ z w‖ ≤ 8 * C * nearness z w := fun z w => by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le]
    calc ‖b z w‖ * (‖f z‖ * z.im ^ 2) = (‖b z w‖ * z.im) * (‖f z‖ * z.im) := by ring
      _ ≤ (8 * nearness z w) * C := by
          refine mul_le_mul (norm_beltrami_closeness_sq_le z w) (hC z).1
            (mul_nonneg (norm_nonneg _) z.im_pos.le) (by linarith [hn z w])
      _ = 8 * C * nearness z w := by ring
  have him : Continuous fun x : ℍ × ℍ => ((x.1.im : ℝ) : ℂ) ^ 2 := by fun_prop
  have hc₁ : Continuous (Function.uncurry K₁) :=
    (Complex.continuous_ofReal.comp (continuous_closeness.pow 2)).mul
      (((continuous_beltrami hf).comp continuous_fst).mul him)
  have hc₂ : Continuous (Function.uncurry K₂) :=
    continuous_beltrami_closeness_sq.mul ((hfc.comp continuous_fst).mul him)
  have hi₁ : ∀ (g : moebiusGroup (deckGroup p)) z w, K₁ (g • z) (g • w) = K₁ z w := by
    rintro ⟨_, g, rfl⟩ z w
    change ((closeness ((g : SL(2, ℝ)) • z) ((g : SL(2, ℝ)) • w) ^ 2 : ℝ) : ℂ) *
      (beltrami f ((g : SL(2, ℝ)) • z) * ((g : SL(2, ℝ)) • z).im ^ 2) = _
    rw [closeness_smul, beltrami_smul_mul_im_sq _ hf (hinv g g.2)]
  have hi₂ : ∀ (g : moebiusGroup (deckGroup p)) z w, K₂ (g • z) (g • w) = K₂ z w := by
    rintro ⟨_, g, rfl⟩ z w
    change beltrami (fun z => ((closeness z ((g : SL(2, ℝ)) • w) ^ 2 : ℝ) : ℂ))
      ((g : SL(2, ℝ)) • z) * (f ((g : SL(2, ℝ)) • z) * ((g : SL(2, ℝ)) • z).im ^ 2) = b z w * _
    rw [beltrami_closeness_sq_smul, apply_smul_of_slash_eq (hinv g g.2),
      ← im_smul_mul_denom (g : SL(2, ℝ)) z]
    ring
  -- integration by parts in a disc
  have hparts : ∀ w, ∫ z, K₁ z w = -∫ z, K₂ z w := fun w => by
    have hsymm : ∀ z, nearness z w = nearness w z := fun z => by
      rw [nearness, nearness, dist_comm]
    have j : ∀ K : ℍ → ℍ → ℂ, Continuous (Function.uncurry K) →
        (∀ z w, ‖K z w‖ ≤ 8 * C * nearness z w) → Integrable fun z => K z w := fun K hK hM =>
      ((integrable_nearness w).const_mul (8 * C)).mono'
        (hK.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (.of_forall fun z => (hM z w).trans_eq (by rw [hsymm]))
    have hB := contDiffOn_closeness_sq w
    have h := integral_beltrami_eq_zero (f := fun z => ((closeness z w ^ 2 : ℝ) : ℂ) * f z)
      (hB.mul hf) (((hasCompactSupport_closeness w).comp_left
        (g := fun s : ℝ => ((s ^ 2 : ℝ) : ℂ)) (by simp)).mul_right)
    rw [← add_eq_zero_iff_eq_neg, ← integral_add (j K₁ hc₁ hK₁) (j K₂ hc₂ hK₂), ← h]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have h1 := beltrami_mul ((hB.contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).differentiableAt one_ne_zero) (hfd z)
    simp only [h1, K₁, K₂, b]
    ring
  obtain ⟨c, hc, hcz⟩ := exists_integral_closeness_sq
  have h1 := integral_swap_of_invariant hD hi₁
    (integrable_of_le_nearness hc₁ hK₁ (volume_sheet_lt_top hp))
  have h2 := integral_swap_of_invariant hD hi₂
    (integrable_of_le_nearness hc₂ hK₂ (volume_sheet_lt_top hp))
  have e1 : ∀ z, ∫ w, K₁ z w = c * (beltrami f z * z.im ^ 2) := fun z => by
    rw [integral_mul_const, integral_complex_ofReal, hcz]
  have e2 : ∀ z, ∫ w, K₂ z w = 0 := fun z => by
    rw [integral_mul_const, integral_beltrami_closeness_sq, zero_mul]
  simp only [hparts, integral_neg, ← h2, e2, integral_zero, neg_zero, e1, integral_const_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hc.ne')

end FurtherNotions.WeilPetersson
