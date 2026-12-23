/-
The derivative of equivariant maps of the half-plane as an operator with closed range.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.CutoffMeasure

/-!
# The derivative on equivariant maps

Equivariant maps of the half-plane with square integrable derivatives form a Banach space, and
equivariant one-forms `F dz` a Hilbert space.  Every such form is the derivative `∂φ` of an
equivariant map plus a holomorphic form.

## Main definitions

* `FurtherTheory.Faithful.IsCutoff.sobolevSpace`: the equivariant maps with their derivatives.
* `FurtherTheory.Faithful.IsCutoff.formSpace`: the square integrable equivariant forms.
* `FurtherTheory.Faithful.holomorphicForms`: the holomorphic equivariant forms.

## Main results

* `FurtherTheory.Faithful.IsCutoff.exists_eq_formClass`: Weyl's lemma for equivariant forms.
* `FurtherTheory.Faithful.IsCutoff.finiteDimensional_holomorphic`: finitely many holomorphic forms.
* `FurtherTheory.Faithful.IsCutoff.exists_eq_add_holomorphicClass`: the Hodge decomposition.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal NNReal MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {χ : ℂ → ℝ}

/-- The product of the cut-off with a square integrable function is integrable, with support in
that of the cut-off. -/
theorem IsCutoff.integrable_smul (hχ : IsCutoff ι χ) (u : Lp V 2 (cutoffMeasure χ)) :
    Integrable fun z => χ z • u z := by
  have := hχ.isFiniteMeasure
  have h := (integrable_withDensity_iff_integrable_smul'
    hχ.contDiff.continuous.measurable.ennreal_ofReal (by simp)).1
    ((Lp.memLp u).integrable one_le_two)
  simpa only [ENNReal.toReal_ofReal (hχ.nonneg _)] using h

/-- The inner product of a function continuous on the half-plane with a square integrable one. -/
theorem IsCutoff.inner_toLp (hχ : IsCutoff ι χ) {F : ℂ → V} (hF : ContinuousOn F upperHalfPlaneSet)
    (u : Lp V 2 (cutoffMeasure χ)) :
    inner ℂ ((hχ.memLp hF).toLp F) u = ∫ z, inner ℂ (F z) (χ z • u z) := by
  have e : inner ℂ ((hχ.memLp hF).toLp F) u = ∫ z, inner ℂ (F z) (u z) ∂cutoffMeasure χ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hχ.memLp hF).coeFn_toLp] with z hz
    rw [hz]
  refine e.trans ((integral_withDensity_eq_integral_toReal_smul
    hχ.contDiff.continuous.measurable.ennreal_ofReal (by simp) _).trans
      (integral_congr_ae (Eventually.of_forall fun z => ?_)))
  simp only [ENNReal.toReal_ofReal (hχ.nonneg _), Complex.real_smul, ← Complex.coe_smul (χ z) (u z),
    inner_smul_right]

omit [InnerProductSpace ℂ V] in
/-- The class of a function continuous on the half-plane is this function where the cut-off does not
vanish. -/
theorem IsCutoff.smul_toLp_ae (hχ : IsCutoff ι χ) [NormedSpace ℝ V] {F : ℂ → V}
    (hF : ContinuousOn F upperHalfPlaneSet) :
    (fun z => χ z • (hχ.memLp hF).toLp F z) =ᵐ[volume] fun z => χ z • F z := by
  filter_upwards [(ae_withDensity_iff hχ.contDiff.continuous.measurable.ennreal_ofReal).1
    (hχ.memLp hF).coeFn_toLp] with z hz
  by_cases h0 : χ z = 0
  · simp [h0]
  · rw [hz (by simpa using (hχ.nonneg z).lt_of_ne' h0)]

variable (ι R) in
/-- The smooth equivariant forms. -/
def equivariantForms : Submodule ℂ (ℂ → V) where
  carrier := {F | IsEquivariantForm ι R F ∧ ContDiffOn ℝ ∞ F upperHalfPlaneSet}
  add_mem' := fun {F G} hF hG => ⟨fun γ z hz => by
    rw [Pi.add_apply, Pi.add_apply, smul_add, hF.1 γ z hz, hG.1 γ z hz, map_add], hF.2.add hG.2⟩
  zero_mem' := ⟨fun γ z _ => by simp, contDiffOn_const⟩
  smul_mem' := fun c F hF => ⟨fun γ z hz => by
    rw [Pi.smul_apply, Pi.smul_apply, smul_comm, hF.1 γ z hz, map_smul],
    contDiffOn_const.smul hF.2⟩

/-- The class of a smooth equivariant form. -/
def IsCutoff.formClass (hχ : IsCutoff ι χ) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) :
    equivariantForms ι R →ₗ[ℂ] Lp V 2 (cutoffMeasure χ) where
  toFun F := (hχ.memLp F.2.2.continuousOn).toLp
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' _ _ := MemLp.toLp_const_smul _ _

/-- The sum of the translates of an integrable form over the cut-off is locally integrable. -/
theorem IsCutoff.locallyIntegrableOn_formSum (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
    (u : Lp V 2 (cutoffMeasure χ)) :
    LocallyIntegrableOn (formSum ι R fun z => χ z • u z) upperHalfPlaneSet := by
  refine (locallyIntegrableOn_iff isOpen_upperHalfPlaneSet.isLocallyClosed).2 fun K hKU hK => ?_
  obtain ⟨S, -, hS⟩ := exists_finset_formSum (R := R) h hK hKU hχ.hasCompactSupport.isCompact
    hχ.tsupport_subset
  have hsupp : Function.support (fun z => χ z • u z) ⊆ tsupport χ := fun z hz =>
    subset_tsupport _ fun hn => hz (by simp [hn])
  refine IntegrableOn.congr_fun ?_ (fun z hz => (hS _ hsupp z hz).symm) hK.measurableSet
  refine integrable_finsetSum _ fun γ _ => ?_
  have h1 := (integrableOn_comp_moebius (ι γ) (f := fun z => R γ⁻¹ (χ z • u z))
    ((R γ⁻¹).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      (hχ.integrable_smul u)).integrableOn).mono_set hKU
  have hd : ∀ z ∈ upperHalfPlaneSet, deriv (moebius (ι γ)) z ≠ 0 := fun z hz => by
    rw [(hasDerivAt_moebius _ hz).deriv]
    exact inv_ne_zero (pow_ne_zero 2 (denom_moebius_ne_zero _ hz))
  have hdc : ContinuousOn (deriv (moebius (ι γ))) K :=
    (((differentiableOn_halfPlane_moebius (ι γ)).analyticOnNhd
      isOpen_upperHalfPlaneSet).deriv.continuousOn).mono hKU
  have h2 : ContinuousOn
      (fun z => deriv (moebius (ι γ)) z / (‖deriv (moebius (ι γ)) z‖ ^ 2 : ℝ)) K :=
    hdc.div (by fun_prop) fun z hz => by simpa using hd z (hKU hz)
  refine (h1.continuousOn_smul h2 hK).congr_fun (fun z hz => ?_) hK.measurableSet
  have h0 : ((‖deriv (moebius (ι γ)) z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by simpa using hd z (hKU hz)
  beta_reduce
  rw [← Complex.coe_smul, smul_smul, div_mul_cancel₀ _ h0]

/-- The derivative of the conjugate of a function times a vector. -/
theorem dz_conj_smul {ψ : ℂ → ℂ} {z : ℂ} (hψ : DifferentiableAt ℝ ψ z) (v : V) :
    dz (fun w => conj (ψ w) • v) z = conj (wirtingerBar ψ z) • v := by
  refine (dz_eq_of_hasFDerivAt (b := conj (wirtinger ψ z) • v)
    ((conjCLE.hasFDerivAt.comp z hψ.hasFDerivAt).smul_const v) fun w => ?_).1
  have e := fderiv_apply_eq_dz ψ z w
  rw [dz_eq_wirtinger, dzbar_eq_wirtingerBar] at e
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, e]
  simp only [smul_eq_mul, ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_add, map_mul, conj_conj,
    add_smul, mul_smul]
  exact add_comm _ _

/-- A property that holds almost everywhere on the half-plane holds at almost every translate. -/
theorem ae_moebius (a : SL(2, ℝ)) {p : ℂ → Prop}
    (h : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, p z) :
    ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, p (moebius a z) := by
  rw [ae_restrict_iff' isOpen_upperHalfPlaneSet.measurableSet, ae_iff] at h ⊢
  refine measure_mono_null (fun z hz => ?_)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (((differentiableOn_halfPlane_moebius a⁻¹).restrictScalars ℝ).mono fun z hz => ?_) h)
  · simp only [Set.mem_ofPred_eq, Classical.not_imp] at hz
    exact ⟨moebius a z, by simpa using ⟨moebius_mem a hz.1, hz.2⟩, moebius_inv_moebius a hz.1⟩
  · simp only [Set.mem_ofPred_eq, Classical.not_imp] at hz
    exact hz.1

/-- The Weyl lemma for a form orthogonal to the derivatives of all equivariant maps: the sum of the
translates of its product with the cut-off is holomorphic. -/
theorem IsCutoff.exists_holomorphicForm [FiniteDimensional ℂ V] (hχ : IsCutoff ι χ)
    (h : IsProperCocompact ι) {u : Lp V 2 (cutoffMeasure χ)}
    (hu : ∀ φ : ℂ → V, IsAffineEquivariant ι R 0 φ → ContDiffOn ℝ ∞ φ upperHalfPlaneSet →
      ∫ z, inner ℂ (dz φ z) (χ z • u z) = 0) :
    ∃ f ∈ equivariantForms ι R, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (formSum ι R fun z => χ z • u z) =ᵐ[volume.restrict upperHalfPlaneSet] f := by
  have hsupp : Function.support (fun z => χ z • u z) ⊆ tsupport χ := fun z hz =>
    subset_tsupport _ fun hn => hz (by simp [hn])
  have hχc := hχ.hasCompactSupport.isCompact
  set A := formSum ι R fun z => χ z • u z with hA
  have hAe : IsEquivariantForm ι R A := isEquivariantForm_formSum h hχc hχ.tsupport_subset hsupp
  obtain ⟨P, -, hPd, -, hAP, -⟩ := exists_harmonic_primitive
    (hχ.locallyIntegrableOn_formSum (R := R) h u) (locallyIntegrableOn_const (0 : V) :
      LocallyIntegrableOn (fun _ : ℂ => (0 : V)) upperHalfPlaneSet volume) fun ψ hψ hψc hψU v => by
    refine ⟨?_, by simp⟩
    have h1 : ∀ z, DifferentiableAt ℝ ψ z := hψ.differentiable (by simp)
    let Ψ : ℂ → V := fun z => conj (ψ z) • v
    have hts : tsupport Ψ ⊆ tsupport ψ := closure_mono fun z hz hn => hz (by simp [Ψ, hn])
    have hΨ : ContDiff ℝ ∞ Ψ := (conjCLE.contDiff.comp hψ).smul contDiff_const
    have hΨ1 : ContDiff ℝ 1 Ψ := hΨ.of_le (by norm_num)
    have hΨc : HasCompactSupport Ψ := hψc.of_isClosed_subset (isClosed_tsupport _) hts
    have hΨU := hts.trans hψU
    have hdc : Continuous (dz Ψ) :=
      continuousOn_univ.1 (continuousOn_dz isOpen_univ hΨ1.contDiffOn).1
    have hds : tsupport (dz Ψ) ⊆ tsupport Ψ := closure_minimal (fun z hz => by_contra fun hn =>
      hz (dz_of_notMem_tsupport hn).1) (isClosed_tsupport _)
    have e := integral_inner_formSum (R := R) h hχc hχ.tsupport_subset (hχ.integrable_smul u) hsupp
      hdc (hΨc.of_isClosed_subset (isClosed_tsupport _) hds) (hds.trans hΨU)
    obtain ⟨g1, g2⟩ := h.isAffineEquivariant_periodize (R := R) hΨ hΨc hΨU
    rw [← hu _ g1 g2]
    refine Eq.trans ?_ (e.trans ?_) <;> refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    · simp only [Ψ, dz_conj_smul (h1 z), inner_smul_left, conj_conj]
      exact mul_comm _ _
    · by_cases hz : z ∈ upperHalfPlaneSet
      · simp only [dz_periodize_eq_formSum h hΨ1 hΨc hΨU hz]
      · have h0 : χ z = 0 := by_contra fun hn => hz (hχ.tsupport_subset (subset_tsupport _ hn))
        simp [h0]
  refine ⟨dz P, ⟨fun γ => ?_, (hPd.contDiffOn isOpen_upperHalfPlaneSet).restrict_scalars ℝ⟩, hPd,
    hAP⟩
  have hmo := (differentiableOn_halfPlane_moebius (ι γ))
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_upperHalfPlaneSet
    (ContinuousOn.smul ((hmo.analyticOnNhd isOpen_upperHalfPlaneSet).deriv.continuousOn)
      (hPd.continuousOn.comp hmo.continuousOn fun z hz => moebius_mem _ hz))
    ((R γ).continuous.comp_continuousOn hPd.continuousOn)
  filter_upwards [hAP, ae_moebius (ι γ) hAP,
    ae_restrict_mem isOpen_upperHalfPlaneSet.measurableSet] with z h1 h2 hz
  rw [← h1, ← h2, hAe γ z hz]

/-- The pairing of an equivariant form with a function over the cut-off, through the sum of the
translates of the function. -/
theorem IsCutoff.integral_inner_smul_eq (hχ : IsCutoff ι χ) (h : IsProperCocompact ι) {G F : ℂ → V}
    (hG : IsEquivariantForm ι R G) (hGc : ContinuousOn G upperHalfPlaneSet) (hF : Integrable F)
    (hFs : Function.support F ⊆ tsupport χ) :
    ∫ z, inner ℂ (G z) (F z) = ∫ z, inner ℂ (G z) (χ z • formSum ι R F z) := by
  have hts : tsupport (fun z => χ z • G z) ⊆ tsupport χ := tsupport_smul_subset_left χ _
  have e := integral_inner_formSum (R := R) h hχ.hasCompactSupport.isCompact hχ.tsupport_subset hF
    hFs (ψ := fun z => χ z • G z) (ContinuousOn.continuous_of_tsupport_subset
      (hχ.contDiff.continuous.continuousOn.smul hGc) isOpen_upperHalfPlaneSet
      (hts.trans hχ.tsupport_subset)) hχ.hasCompactSupport.smul_right
    (hts.trans hχ.tsupport_subset)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) (e.symm.trans
    (integral_congr_ae (Eventually.of_forall fun z => ?_)))
  · by_cases hz : z ∈ upperHalfPlaneSet
    · simp only [hχ.formSum_smul h hG hz]
    · have h0 : F z = 0 := by_contra fun hn => hz (hχ.tsupport_subset (hFs hn))
      simp [h0]
  · simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, conj_ofReal]

/-- A holomorphic form is orthogonal to the derivatives of equivariant maps. -/
theorem IsCutoff.integral_inner_smul_dz_eq_zero [FiniteDimensional ℂ V] (hχ : IsCutoff ι χ)
    (h : IsProperCocompact ι) {F : ℂ → V} (hF : IsEquivariantForm ι R F)
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    {φ : ℂ → V} (hφ : IsAffineEquivariant ι R 0 φ) (hφd : ContDiffOn ℝ ∞ φ upperHalfPlaneSet) :
    ∫ z, inner ℂ (F z) (χ z • dz φ z) = 0 := by
  have := FiniteDimensional.complete ℂ V
  let ψ : ℂ → V := fun z => χ z • φ z
  have hts : tsupport ψ ⊆ tsupport χ := tsupport_smul_subset_left χ _
  have hψU := hts.trans hχ.tsupport_subset
  have hψ : ContDiff ℝ 1 ψ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ upperHalfPlaneSet
    · exact ((hχ.contDiff.contDiffAt.smul (hφd.contDiffAt
        (isOpen_upperHalfPlaneSet.mem_nhds hz))).of_le (by norm_num))
    · exact contDiffAt_const (c := (0 : V)).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun hn => hz (hψU hn))
  have hψc : HasCompactSupport ψ := hχ.hasCompactSupport.smul_right
  have hds : tsupport (dz ψ) ⊆ tsupport ψ := closure_minimal (fun z hz => by_contra fun hn =>
    hz (dz_of_notMem_tsupport hn).1) (isClosed_tsupport _)
  have hF1 := dzbar_eq_zero_of_differentiableOn hFd
  rw [← (integral_inner_dz_eq_zero isOpen_upperHalfPlaneSet hF1.1 hψ hψc hψU).1 hF1.2,
    hχ.integral_inner_smul_eq h hF hFd.continuousOn (Continuous.integrable_of_hasCompactSupport
      (continuousOn_univ.1 (continuousOn_dz isOpen_univ hψ.contDiffOn).1)
      (hψc.of_isClosed_subset (isClosed_tsupport _) hds))
      ((subset_tsupport _).trans (hds.trans hts))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  · have e : φ =ᶠ[𝓝 z] periodize ι fun γ w => R γ⁻¹ (ψ w) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
      exact (hχ.periodize_smul h hφ hw).symm
    simp only [(dz_congr e).1, dz_periodize_eq_formSum h hψ hψc hψU hz]
  · have h0 : χ z = 0 := by_contra fun hn => hz (hχ.tsupport_subset (subset_tsupport _ hn))
    simp [h0]

/-- The square integrable equivariant forms: the closure of the smooth ones. -/
def IsCutoff.formSpace (hχ : IsCutoff ι χ) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) :
    Submodule ℂ (Lp V 2 (cutoffMeasure χ)) :=
  (LinearMap.range (hχ.formClass R)).topologicalClosure

/-- **Weyl's lemma for equivariant forms**: a square integrable equivariant form orthogonal to the
derivatives of equivariant maps is holomorphic. -/
theorem IsCutoff.exists_eq_formClass [FiniteDimensional ℂ V] (hχ : IsCutoff ι χ)
    (h : IsProperCocompact ι) {u : Lp V 2 (cutoffMeasure χ)} (hu : u ∈ hχ.formSpace R)
    (horth : ∀ φ : ℂ → V, IsAffineEquivariant ι R 0 φ → ContDiffOn ℝ ∞ φ upperHalfPlaneSet →
      ∫ z, inner ℂ (dz φ z) (χ z • u z) = 0) :
    ∃ f : equivariantForms ι R,
      DifferentiableOn ℂ f.1 upperHalfPlaneSet ∧ u = hχ.formClass R f := by
  obtain ⟨f, hf, hfd, hae⟩ := hχ.exists_holomorphicForm h horth
  refine ⟨⟨f, hf⟩, hfd, ?_⟩
  have hsupp : Function.support (fun z => χ z • u z) ⊆ tsupport χ := fun z hz =>
    subset_tsupport _ fun hn => hz (by simp [hn])
  have hmem : u - hχ.formClass R ⟨f, hf⟩ ∈ hχ.formSpace R := sub_mem hu
    (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ _))
  have hperp : u - hχ.formClass R ⟨f, hf⟩ ∈ (hχ.formSpace R)ᗮ := by
    rw [formSpace, Submodule.orthogonal_closure]
    rintro _ ⟨G, rfl⟩
    rw [inner_sub_right, sub_eq_zero]
    refine (hχ.inner_toLp G.2.2.continuousOn _).trans (Eq.trans ?_
      (hχ.inner_toLp G.2.2.continuousOn _).symm)
    rw [hχ.integral_inner_smul_eq h G.2.1 G.2.2.continuousOn (hχ.integrable_smul u) hsupp]
    refine integral_congr_ae ?_
    filter_upwards [hχ.smul_toLp_ae hf.2.continuousOn,
      (ae_restrict_iff' isOpen_upperHalfPlaneSet.measurableSet).1 hae] with z h1 h2
    refine congrArg (inner ℂ (G.1 z)) (Eq.trans ?_ h1.symm)
    by_cases hz : z ∈ upperHalfPlaneSet
    · rw [h2 hz]
    · have h0 : χ z = 0 := by_contra fun hn => hz (hχ.tsupport_subset (subset_tsupport _ hn))
      rw [h0, zero_smul, zero_smul]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (hperp _ hmem))

/-- A holomorphic equivariant form whose primitive vanishes at the translates of `i` under
generators is zero over the cut-off. -/
theorem IsCutoff.formClass_eq_zero [FiniteDimensional ℂ V] (hχ : IsCutoff ι χ)
    (h : IsProperCocompact ι) {S : Set Γ} (hS : Subgroup.closure S = ⊤) (f : equivariantForms ι R)
    (hf : DifferentiableOn ℂ f.1 upperHalfPlaneSet)
    (h0 : ∀ γ ∈ S, ∫ t in (0 : ℝ)..1,
      (moebius (ι γ) I - I) • f.1 (I + t • (moebius (ι γ) I - I)) = 0) :
    hχ.formClass R f = 0 := by
  have := FiniteDimensional.complete ℂ V
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hconv : Convex ℝ upperHalfPlaneSet := convex_halfSpace_im_gt 0
  obtain ⟨P, hP⟩ := hconv.exists_forall_hasDerivWithinAt hf
  have hP' : ∀ z ∈ upperHalfPlaneSet, HasDerivAt P (f.1 z) z := fun z hz =>
    (hP z hz).hasDerivAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  -- the primitive that vanishes at `i`
  let F : ℂ → V := fun z => P z - P I
  have hF : ∀ z ∈ upperHalfPlaneSet, HasDerivAt F (f.1 z) z := fun z hz => (hP' z hz).sub_const _
  have hFS : ∀ γ ∈ S, F (moebius (ι γ) I) = 0 := fun γ hγ => by
    have hm := moebius_mem (ι γ) hI
    have hseg : ∀ t ∈ uIcc (0 : ℝ) 1, I + t • (moebius (ι γ) I - I) ∈ upperHalfPlaneSet :=
      fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        exact hconv.add_smul_sub_mem hI hm ht
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => P (I + t • (moebius (ι γ) I - I)))
        ((moebius (ι γ) I - I) • f.1 (I + t • (moebius (ι γ) I - I))) t := fun t ht => by
      refine (hP' _ (hseg t ht)).scomp t ?_
      simpa using ((hasDerivAt_id t).smul_const (moebius (ι γ) I - I)).const_add I
    have hc : ContinuousOn (fun t : ℝ => (moebius (ι γ) I - I) •
        f.1 (I + t • (moebius (ι γ) I - I))) (uIcc 0 1) :=
      (hf.continuousOn.comp (by fun_prop) hseg).const_smul _
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    rw [h0 γ hγ] at e
    simpa [F] using e.symm
  have hgen : ∀ γ ∈ S, ∀ z ∈ upperHalfPlaneSet, F (moebius (ι γ) z) = R γ (F z) :=
    fun γ hγ z hz => by
    have hd : ∀ w ∈ upperHalfPlaneSet, HasDerivAt (fun w => F (moebius (ι γ) w) - R γ (F w)) 0 w :=
      fun w hw => by
      have h1 := (hF _ (moebius_mem (ι γ) hw)).scomp w
        (differentiableAt_moebius (ι γ) hw).hasDerivAt
      have h2 := ((R γ).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt w
        (hF w hw)
      refine (h1.sub h2).congr_deriv ?_
      rw [f.2.1 γ w hw]
      exact sub_self _
    have hc := hconv.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_upperHalfPlaneSet hw, (hd w hw).hasFDerivAt.fderiv]
        ext
        simp) hz hI
    rw [← sub_eq_zero, hc, hFS γ hγ]
    simp [F]
  have hall : ∀ γ, ∀ z ∈ upperHalfPlaneSet, F (moebius (ι γ) z) = R γ (F z) := fun γ => by
    have hγ : γ ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top γ
    induction hγ using Subgroup.closure_induction with
    | mem γ hγ => exact hgen γ hγ
    | one => exact fun z hz => by simp [moebius_one hz]
    | mul γ δ _ _ h1 h2 =>
      intro z hz
      rw [map_mul, moebius_mul _ _ hz, h1 _ (moebius_mem _ hz), h2 z hz, map_mul]
      rfl
    | inv γ _ h1 =>
      intro z hz
      have e := h1 _ (moebius_mem (ι γ⁻¹) hz)
      rw [map_inv, moebius_moebius_inv _ hz] at e
      rw [map_inv, map_inv, e]
      exact ((R γ).symm_apply_apply _).symm
  have hequi : IsAffineEquivariant ι R 0 F := fun γ z hz => by
    rw [Pi.zero_apply, zero_add, hall γ z hz]
  have hFd : DifferentiableOn ℂ F upperHalfPlaneSet := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hdz : ∀ z ∈ upperHalfPlaneSet, dz F z = f.1 z ∧ dzbar F z = 0 := fun z hz =>
    dz_eq_of_hasFDerivAt ((hF z hz).hasFDerivAt.restrictScalars ℝ) fun v => by simp
  have e := hχ.lintegral_dzbar_eq (R := R) h hequi
    ((hFd.contDiffOn isOpen_upperHalfPlaneSet).restrict_scalars ℝ)
  have hae : ∀ᵐ z ∂cutoffMeasure χ, z ∈ upperHalfPlaneSet :=
    hχ.ae_cutoffMeasure (Eventually.of_forall fun z hz => hχ.tsupport_subset hz)
  rw [lintegral_congr_ae (g := fun _ => 0) (hae.mono fun z hz => by simp [(hdz z hz).2]),
    lintegral_zero, lintegral_congr_ae (g := fun z => ‖f.1 z‖ₑ ^ 2)
      (hae.mono fun z hz => by simp [(hdz z hz).1])] at e
  have hm : AEMeasurable (fun z => ‖f.1 z‖ₑ ^ 2) (cutoffMeasure χ) :=
    ((hχ.memLp hf.continuousOn).aestronglyMeasurable.enorm).pow_const 2
  rw [eq_comm, lintegral_eq_zero_iff' hm] at e
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [e, (hχ.memLp f.2.2.continuousOn).coeFn_toLp] with z h1 h2
  refine h2.trans ?_
  simpa using h1

variable (ι R) in
/-- The holomorphic equivariant forms. -/
def holomorphicForms : Submodule ℂ (ℂ → V) where
  carrier := {f | IsEquivariantForm ι R f ∧ DifferentiableOn ℂ f upperHalfPlaneSet}
  add_mem' := fun {f f'} hf hf' => ⟨fun γ z hz => by
    rw [Pi.add_apply, Pi.add_apply, smul_add, hf.1 γ z hz, hf'.1 γ z hz, map_add], hf.2.add hf'.2⟩
  zero_mem' := ⟨fun γ z _ => by simp, differentiableOn_const _⟩
  smul_mem' := fun c f hf => ⟨fun γ z hz => by
    rw [Pi.smul_apply, Pi.smul_apply, smul_comm, hf.1 γ z hz, map_smul], hf.2.const_smul c⟩

/-- Holomorphic forms are smooth. -/
theorem holomorphicForms_le [CompleteSpace V] : holomorphicForms ι R ≤ equivariantForms ι R :=
  fun _ hf => ⟨hf.1, (hf.2.contDiffOn isOpen_upperHalfPlaneSet).restrict_scalars ℝ⟩

/-- The class of a holomorphic equivariant form. -/
def IsCutoff.holomorphicClass [CompleteSpace V] (hχ : IsCutoff ι χ) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) :
    holomorphicForms ι R →ₗ[ℂ] Lp V 2 (cutoffMeasure χ) :=
  (hχ.formClass R).comp (Submodule.inclusion holomorphicForms_le)

/-- The holomorphic equivariant forms of a finitely generated group have finite dimension. -/
theorem IsCutoff.finiteDimensional_holomorphic [CompleteSpace V] [FiniteDimensional ℂ V]
    (hχ : IsCutoff ι χ) (h : IsProperCocompact ι) (hΓ : Group.FG Γ) :
    FiniteDimensional ℂ (LinearMap.range (hχ.holomorphicClass R)) := by
  obtain ⟨S, hS⟩ := hΓ.out
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hi : ∀ f ∈ holomorphicForms ι R, ∀ γ, IntervalIntegrable
      (fun t : ℝ => (moebius (ι γ) I - I) • f (I + t • (moebius (ι γ) I - I))) volume 0 1 :=
    fun f hf γ => ContinuousOn.intervalIntegrable ((hf.2.continuousOn.comp (by fun_prop)
      fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        exact (convex_halfSpace_im_gt 0).add_smul_sub_mem hI (moebius_mem (ι γ) hI)
          ht).const_smul _)
  let Q : holomorphicForms ι R →ₗ[ℂ] (S → V) :=
    { toFun := fun f γ => ∫ t in (0 : ℝ)..1,
        (moebius (ι γ) I - I) • f.1 (I + t • (moebius (ι γ) I - I))
      map_add' := fun f f' => funext fun γ => by
        rw [Pi.add_apply, ← intervalIntegral.integral_add (hi _ f.2 γ) (hi _ f'.2 γ)]
        simp only [← smul_add]
        rfl
      map_smul' := fun c f => funext fun γ => by
        rw [RingHom.id_apply, Pi.smul_apply, ← intervalIntegral.integral_smul]
        simp only [smul_comm c]
        rfl }
  have hle : LinearMap.ker Q ≤ LinearMap.ker (hχ.holomorphicClass R) := fun f hf =>
    hχ.formClass_eq_zero h hS ⟨f.1, holomorphicForms_le f.2⟩ f.2.2
      fun γ hγ => congrFun (LinearMap.mem_ker.1 hf) ⟨γ, hγ⟩
  have : FiniteDimensional ℂ (holomorphicForms ι R ⧸ LinearMap.ker Q) :=
    Q.quotKerEquivRange.symm.finiteDimensional
  rw [← Submodule.range_liftQ _ _ hle]
  infer_instance

/-- The derivatives of a smooth function are smooth. -/
theorem contDiffOn_dz {φ : ℂ → V} (hφ : ContDiffOn ℝ ∞ φ upperHalfPlaneSet) :
    ContDiffOn ℝ ∞ (dz φ) upperHalfPlaneSet ∧ ContDiffOn ℝ ∞ (dzbar φ) upperHalfPlaneSet := by
  have h := hφ.fderiv_of_isOpen isOpen_upperHalfPlaneSet (m := ∞) (by simp)
  have hv : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun z => fderiv ℝ φ z v) upperHalfPlaneSet := fun v =>
    h.clm_apply contDiffOn_const
  exact ⟨contDiffOn_const.smul ((hv 1).sub (contDiffOn_const.smul (hv I))),
    contDiffOn_const.smul ((hv 1).add (contDiffOn_const.smul (hv I)))⟩

/-- A smooth equivariant map with its two derivatives. -/
def IsCutoff.jet (hχ : IsCutoff ι χ) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) : equivariantMaps ι R →ₗ[ℂ]
    Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ) :=
  have hd : ∀ φ ∈ equivariantMaps ι R, ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ φ z :=
    fun φ hφ z hz => (hφ.2.differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  (hχ.toLp id (fun φ hφ => hφ.2.continuousOn) (fun _ _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl).prod
    ((hχ.toLp dz (fun φ hφ => (contDiffOn_dz hφ.2).1.continuousOn)
      (fun φ hφ φ' hφ' z hz => (dz_add (hd φ hφ z hz) (hd φ' hφ' z hz)).1)
      (fun c φ hφ z hz => (dz_const_smul c (hd φ hφ z hz)).1)).prod
    (hχ.toLp dzbar (fun φ hφ => (contDiffOn_dz hφ.2).2.continuousOn)
      (fun φ hφ φ' hφ' z hz => (dz_add (hd φ hφ z hz) (hd φ' hφ' z hz)).2)
      (fun c φ hφ z hz => (dz_const_smul c (hd φ hφ z hz)).2)))

/-- The equivariant maps with square integrable derivatives: the closure of the smooth ones. -/
def IsCutoff.sobolevSpace (hχ : IsCutoff ι χ) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) : Submodule ℂ
    (Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ)) :=
  (LinearMap.range (hχ.jet R)).topologicalClosure

/-- A closed property of the smooth equivariant maps holds on the whole space. -/
theorem IsCutoff.sobolevSpace_induction (hχ : IsCutoff ι χ) {p : Lp V 2 (cutoffMeasure χ) ×
    Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ) → Prop} (hp : IsClosed {X | p X})
    (hjet : ∀ φ, p (hχ.jet R φ)) {X : Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ) ×
      Lp V 2 (cutoffMeasure χ)} (hX : X ∈ hχ.sobolevSpace R) : p X :=
  closure_minimal (t := {X | p X}) (by rintro _ ⟨φ, rfl⟩; exact hjet φ) hp
    (show X ∈ closure (LinearMap.range (hχ.jet R) : Set _) from hX)

/-- The classes of the constant maps with invariant value. -/
def IsCutoff.constants (hχ : IsCutoff ι χ) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) :
    Submodule ℂ (Lp V 2 (cutoffMeasure χ)) where
  carrier := {u | ∃ v, (∀ γ, R γ v = v) ∧ u = (hχ.memLp continuousOn_const).toLp fun _ => v}
  add_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨v + w, fun γ => by rw [map_add, hv, hw], (MemLp.toLp_add _ _).symm⟩
  zero_mem' := ⟨0, fun γ => map_zero _, (MemLp.toLp_zero _).symm⟩
  smul_mem' := by
    rintro c _ ⟨v, hv, rfl⟩
    exact ⟨c • v, fun γ => by rw [map_smul, hv], (MemLp.toLp_const_smul _ _).symm⟩

/-- The constant maps have finite dimension. -/
theorem IsCutoff.finiteDimensional_constants [FiniteDimensional ℂ V] (hχ : IsCutoff ι χ) :
    FiniteDimensional ℂ (hχ.constants R) := by
  let T : V →ₗ[ℂ] Lp V 2 (cutoffMeasure χ) :=
    { toFun := fun v => (hχ.memLp continuousOn_const).toLp fun _ => v
      map_add' := fun v w => MemLp.toLp_add _ _
      map_smul' := fun c v => MemLp.toLp_const_smul _ _ }
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range T) ?_
  rintro _ ⟨v, -, rfl⟩
  exact ⟨v, rfl⟩

/-- **The Poincaré inequality on the space of equivariant maps**: orthogonally to the constants the
derivative `∂` bounds the norm. -/
theorem IsCutoff.exists_norm_le [FiniteDimensional ℂ V] (hχ : IsCutoff ι χ)
    (h : IsProperCocompact ι) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) :
    ∃ C : ℝ, ∀ X ∈ hχ.sobolevSpace R, X.1 ∈ (hχ.constants R)ᗮ → ‖X‖ ≤ C * ‖X.2.1‖ := by
  have := hχ.finiteDimensional_constants (R := R)
  obtain ⟨C, hC, hP⟩ := hχ.exists_lintegral_sub_le h R
  set K := hχ.constants R with hK
  set C' := (C ^ (1 / 2 : ℝ)).toReal with hC'
  have h1 : ∀ X ∈ hχ.sobolevSpace R, ‖X.1 - K.starProjection X.1‖ ≤ C' * ‖X.2.1‖ := fun X hX => by
    refine hχ.sobolevSpace_induction (p := fun X => ‖X.1 - K.starProjection X.1‖ ≤ C' * ‖X.2.1‖)
      (isClosed_le (by fun_prop) (by fun_prop)) (fun φ => ?_) hX
    obtain ⟨v, hv, hle⟩ := hP φ φ.2.1 φ.2.2
    have hvK : (hχ.memLp continuousOn_const).toLp (fun _ => v) ∈ K := ⟨v, hv, rfl⟩
    have h1 : ‖(hχ.jet R φ).1 - K.starProjection (hχ.jet R φ).1‖ ≤
        ‖(hχ.jet R φ).1 - (hχ.memLp continuousOn_const).toLp (fun _ => v)‖ := by
      rw [Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ (⟨_, hvK⟩ : K)
    refine h1.trans ?_
    have h2 : (hχ.jet R φ).1 - (hχ.memLp continuousOn_const).toLp (fun _ => v) =
        (hχ.memLp (φ.2.2.continuousOn.sub continuousOn_const)).toLp (fun z => φ.1 z - v) :=
      (MemLp.toLp_sub (hχ.memLp φ.2.2.continuousOn) (hχ.memLp continuousOn_const)).symm
    rw [h2]
    exact norm_toLp_le _ (hχ.memLp (contDiffOn_dz φ.2.2).1.continuousOn) hC hle
  have h2 : ∀ X ∈ hχ.sobolevSpace R, ‖X.2.2‖ ≤ ‖X.2.1‖ := fun X hX => by
    refine hχ.sobolevSpace_induction (p := fun X => ‖X.2.2‖ ≤ ‖X.2.1‖)
      (isClosed_le (by fun_prop) (by fun_prop)) (fun φ => ?_) hX
    have hd := contDiffOn_dz φ.2.2
    have h3 := norm_toLp_le (hχ.memLp hd.2.continuousOn) (hχ.memLp hd.1.continuousOn)
      ENNReal.one_ne_top (by rw [one_mul]; exact (hχ.lintegral_dzbar_eq h φ.2.1 φ.2.2).le)
    rwa [ENNReal.one_rpow, ENNReal.toReal_one, one_mul] at h3
  refine ⟨max C' 1, fun X hX hX0 => ?_⟩
  have h3 := h1 X hX
  rw [K.starProjection_apply_eq_zero_iff.2 hX0, sub_zero] at h3
  have hn := norm_nonneg X.2.1
  refine max_le (h3.trans (by gcongr; exact le_max_left _ _)) (max_le ?_ ((h2 X hX).trans ?_)) <;>
    exact le_mul_of_one_le_left hn (le_max_right _ _)

/-- The derivative of a smooth equivariant map is a smooth equivariant form. -/
theorem dz_mem_equivariantForms {φ : ℂ → V} (hφ : φ ∈ equivariantMaps ι R) :
    dz φ ∈ equivariantForms ι R :=
  ⟨fun γ _ hz => (hφ.1.dz_moebius (hφ.2.of_le (by norm_num)) γ hz).1, (contDiffOn_dz hφ.2).1⟩

/-- The derivatives of equivariant maps are equivariant forms. -/
theorem IsCutoff.dz_mem_formSpace (hχ : IsCutoff ι χ) {X : Lp V 2 (cutoffMeasure χ) ×
    Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ)} (hX : X ∈ hχ.sobolevSpace R) :
    X.2.1 ∈ hχ.formSpace R :=
  hχ.sobolevSpace_induction (p := fun X => X.2.1 ∈ hχ.formSpace R)
    ((Submodule.isClosed_topologicalClosure _).preimage (by fun_prop)) (fun φ =>
      Submodule.le_topologicalClosure _ ⟨⟨_, dz_mem_equivariantForms φ.2⟩, rfl⟩) hX

/-- Holomorphic forms are orthogonal to the derivatives of equivariant maps. -/
theorem IsCutoff.inner_holomorphicClass [CompleteSpace V] [FiniteDimensional ℂ V]
    (hχ : IsCutoff ι χ) (h : IsProperCocompact ι) (f : holomorphicForms ι R)
    {X : Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ)}
    (hX : X ∈ hχ.sobolevSpace R) : inner ℂ (hχ.holomorphicClass R f) X.2.1 = 0 := by
  refine hχ.sobolevSpace_induction (p := fun X => inner ℂ (hχ.holomorphicClass R f) X.2.1 = 0)
    (isClosed_eq (by fun_prop) continuous_const) (fun φ => ?_) hX
  refine (hχ.inner_toLp f.2.2.continuousOn _).trans (Eq.trans (integral_congr_ae ?_)
    (hχ.integral_inner_smul_dz_eq_zero h f.2.1 f.2.2 φ.2.1 φ.2.2))
  filter_upwards [hχ.smul_toLp_ae (contDiffOn_dz φ.2.2).1.continuousOn] with z hz
  exact congrArg (inner ℂ (f.1 z)) hz

/-- **The decomposition of equivariant forms**: every square integrable equivariant form is the
derivative of an equivariant map orthogonal to the constants plus a holomorphic form. -/
theorem IsCutoff.exists_eq_add_holomorphicClass [CompleteSpace V] [FiniteDimensional ℂ V]
    (hχ : IsCutoff ι χ) (h : IsProperCocompact ι) {u : Lp V 2 (cutoffMeasure χ)}
    (hu : u ∈ hχ.formSpace R) :
    ∃ X ∈ hχ.sobolevSpace R, X.1 ∈ (hχ.constants R)ᗮ ∧
      ∃ f, u = X.2.1 + hχ.holomorphicClass R f := by
  have := hχ.finiteDimensional_constants (R := R)
  obtain ⟨C, hC⟩ := hχ.exists_norm_le h R
  let W₀ : Submodule ℂ (Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ) ×
      Lp V 2 (cutoffMeasure χ)) :=
    hχ.sobolevSpace R ⊓ (hχ.constants R)ᗮ.comap (LinearMap.fst ℂ _ _)
  have hW₀ : IsClosed (W₀ : Set (Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ) ×
      Lp V 2 (cutoffMeasure χ))) := (Submodule.isClosed_topologicalClosure _).inter
    ((Submodule.isClosed_orthogonal _).preimage continuous_fst)
  have := hW₀.completeSpace_coe
  let D : W₀ →L[ℂ] Lp V 2 (cutoffMeasure χ) :=
    ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)).comp W₀.subtypeL
  have hD : IsClosed (range D) :=
    (D.antilipschitz_of_bound (K := C.toNNReal) fun X => (hC X X.2.1 X.2.2).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))).isClosed_range
        D.uniformContinuous
  let A : Submodule ℂ (Lp V 2 (cutoffMeasure χ)) := LinearMap.range D.toLinearMap
  have hA : CompleteSpace (range D) := hD.completeSpace_coe
  have : CompleteSpace A := hA
  obtain ⟨X, hX⟩ := A.starProjection_apply_mem u
  have hperp := A.sub_starProjection_mem_orthogonal u
  rw [← hX] at hperp
  obtain ⟨f, hf, hfu⟩ := hχ.exists_eq_formClass h (R := R)
    (sub_mem hu (hχ.dz_mem_formSpace X.2.1)) fun φ hφ hφd => by
    obtain ⟨v, hv, hφv⟩ := (hχ.constants R).starProjection_apply_mem
      ((hχ.memLp hφd.continuousOn).toLp φ)
    have hcv : (fun _ => v) ∈ equivariantMaps ι R := ⟨fun γ z _ => by simp [hv γ], contDiffOn_const⟩
    let φ₀ : equivariantMaps ι R :=
      ⟨fun z => φ z - v, sub_mem (show φ ∈ equivariantMaps ι R from ⟨hφ, hφd⟩) hcv⟩
    have h1 : (hχ.jet R φ₀).1 ∈ (hχ.constants R)ᗮ := by
      have e := (hχ.constants R).sub_starProjection_mem_orthogonal
        ((hχ.memLp hφd.continuousOn).toLp φ)
      rw [hφv, ← MemLp.toLp_sub] at e
      exact e
    have h2 : (hχ.jet R φ₀).2.1 = (hχ.memLp (contDiffOn_dz hφd).1.continuousOn).toLp (dz φ) :=
      MemLp.toLp_congr (hχ.memLp (contDiffOn_dz φ₀.2.2).1.continuousOn) _
        (Eventually.of_forall fun z => by simp [φ₀, dz, fderiv_sub_const])
    refine (hχ.inner_toLp (contDiffOn_dz hφd).1.continuousOn _).symm.trans ?_
    rw [← h2]
    exact hperp _ ⟨⟨_, Submodule.le_topologicalClosure _ ⟨φ₀, rfl⟩, h1⟩, rfl⟩
  exact ⟨X, X.2.1, X.2.2, ⟨f.1, f.2.1, hf⟩, by
    rw [← sub_eq_iff_eq_add']
    exact hfu⟩

end FurtherTheory.Faithful
