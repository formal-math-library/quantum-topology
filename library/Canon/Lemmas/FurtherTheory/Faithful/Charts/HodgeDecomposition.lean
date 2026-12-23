/-
The decomposition of an equivariant one-form into an exact and a holomorphic part.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Green
import Canon.Lemmas.FurtherTheory.Faithful.Charts.JetBound
import Canon.Lemmas.FurtherTheory.Faithful.Charts.SmoothLimit

/-!
# The Hodge decomposition of equivariant one-forms

For a unitary representation of a cocompact group of Moebius transformations every smooth
equivariant form `b dz` is `∂x + a dz`, with `x` an equivariant function and `a` holomorphic.

## Main results

* `FurtherTheory.Faithful.exists_eq_dz_add`: the decomposition.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal NNReal MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {χ : ℂ → ℝ}

/-- The sum of the translates of a form is bounded in the mean over a compact set. -/
theorem exists_lintegral_formSum_le (h : IsProperCocompact ι) {K L : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ upperHalfPlaneSet) (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ G : ℂ → V, StronglyMeasurable G → Function.support G ⊆ L →
      ∫⁻ z in K, ‖formSum ι R G z‖ₑ ≤ C * ∫⁻ z, ‖G z‖ₑ := by
  obtain ⟨S, hS, hsum⟩ := exists_finset_formSum (R := R) h hK hKU hL hLU
  have hd : ∀ γ : Γ, ContinuousOn (fun z => deriv (moebius (ι γ)) z) upperHalfPlaneSet := fun γ =>
    ((differentiableOn_halfPlane_moebius (ι γ)).analyticOnNhd
      isOpen_upperHalfPlaneSet).deriv.continuousOn
  choose M hM using fun γ : Γ => hK.exists_bound_of_continuousOn ((hd γ).mono hKU)
  choose C hC hle using fun γ : Γ => exists_setLIntegral_comp_moebius_le (ι γ) hK hKU
    isOpen_upperHalfPlaneSet.measurableSet subset_rfl fun z hz => moebius_mem (ι γ) (hKU hz)
  refine ⟨∑ γ ∈ S, ENNReal.ofReal (M γ) * C γ, ENNReal.sum_ne_top.2 fun γ _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hC γ), fun G hG hGL => ?_⟩
  have hm : ∀ γ : Γ, Measurable fun z => ‖G (moebius (ι γ) z)‖ₑ := fun γ =>
    hG.enorm.comp (measurable_moebius _)
  calc ∫⁻ z in K, ‖formSum ι R G z‖ₑ
      ≤ ∫⁻ z in K, ∑ γ ∈ S, ENNReal.ofReal (M γ) * ‖G (moebius (ι γ) z)‖ₑ := by
        refine setLIntegral_mono_ae' hK.measurableSet (Eventually.of_forall fun z hz => ?_)
        rw [hsum G hGL z hz]
        refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
        rw [enorm_smul, ← ofReal_norm (R γ⁻¹ _), LinearIsometryEquiv.norm_map, ofReal_norm]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hM γ z hz)
    _ = ∑ γ ∈ S, ENNReal.ofReal (M γ) * ∫⁻ z in K, ‖G (moebius (ι γ) z)‖ₑ := by
        rw [lintegral_finsetSum _ fun γ _ => (hm γ).const_mul _]
        exact Finset.sum_congr rfl fun γ _ => lintegral_const_mul _ (hm γ)
    _ ≤ _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun γ _ => ?_
        rw [mul_assoc]
        gcongr
        exact (hle γ fun w => ‖G w‖ₑ).trans
          (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))

/-- The sum of the translates of a difference. -/
theorem formSum_sub (h : IsProperCocompact ι) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) {G G' : ℂ → V} (hG : Function.support G ⊆ L)
    (hG' : Function.support G' ⊆ L) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    formSum ι R (fun w => G w - G' w) z = formSum ι R G z - formSum ι R G' z := by
  obtain ⟨S, -, hsum⟩ := exists_finset_formSum (R := R) h (isCompact_singleton (x := z))
    (by simpa using hz) hL hLU
  rw [hsum _ (fun w hw => by
      by_contra hn
      exact hw (by simp [Function.notMem_support.1 fun hm => hn (hG hm),
        Function.notMem_support.1 fun hm => hn (hG' hm)])) z rfl, hsum G hG z rfl,
    hsum G' hG' z rfl, ← Finset.sum_sub_distrib]
  simp only [map_sub, smul_sub]

/-- The sum of the translates of a form is measurable over a compact set. -/
theorem aestronglyMeasurable_formSum (h : IsProperCocompact ι) {K L : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ upperHalfPlaneSet) (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) {G : ℂ → V}
    (hG : StronglyMeasurable G) (hGL : Function.support G ⊆ L) :
    AEStronglyMeasurable (formSum ι R G) (volume.restrict K) := by
  obtain ⟨S, hS, hsum⟩ := exists_finset_formSum (R := R) h hK hKU hL hLU
  have hd : ∀ γ : Γ, ContinuousOn (fun z => deriv (moebius (ι γ)) z) upperHalfPlaneSet := fun γ =>
    ((differentiableOn_halfPlane_moebius (ι γ)).analyticOnNhd
      isOpen_upperHalfPlaneSet).deriv.continuousOn
  refine AEStronglyMeasurable.congr (f := fun z => ∑ γ ∈ S,
    deriv (moebius (ι γ)) z • R γ⁻¹ (G (moebius (ι γ) z))) ?_
    ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun z hz =>
      (hsum G hGL z hz).symm))
  exact Finset.aestronglyMeasurable_fun_sum _ fun γ _ =>
    (((hd γ).mono hKU).aestronglyMeasurable hK.measurableSet).smul
      ((R γ⁻¹).continuous.comp_stronglyMeasurable
        (hG.comp_measurable (measurable_moebius _))).aestronglyMeasurable

/-- Integrals over the cut-off. -/
theorem IsCutoff.integral_cutoffMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hχ : IsCutoff ι χ) (f : ℂ → E) : ∫ z, f z ∂cutoffMeasure χ = ∫ z, χ z • f z := by
  rw [cutoffMeasure, integral_withDensity_eq_integral_toReal_smul
    hχ.contDiff.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [ENNReal.toReal_ofReal (hχ.nonneg z)])

/-- The square of the norm is the square mean. -/
theorem norm_toLp_sq {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {f : α → V}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  have e := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)
  rw [L2.inner_def] at e
  have e2 : ∫ z, inner ℂ (hf.toLp f z) (hf.toLp f z) ∂μ = ((∫ z, ‖f z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [hz, inner_self_eq_norm_sq_to_K]
    simp
  rw [e2] at e
  exact Complex.ofReal_injective (by rw [e, Complex.ofReal_pow]; rfl)

/-- The norm over the cut-off. -/
theorem IsCutoff.norm_toLp_sq (hχ : IsCutoff ι χ) {F : ℂ → V}
    (hF : ContinuousOn F upperHalfPlaneSet) :
    ‖(hχ.memLp hF).toLp F‖ ^ 2 = ∫ z, χ z * ‖F z‖ ^ 2 :=
  (Faithful.norm_toLp_sq _).trans (hχ.integral_cutoffMeasure _)

variable (R) in
/-- The derivative of equivariant maps, with values square integrable over the cut-off. -/
def IsCutoff.dzLp (hχ : IsCutoff ι χ) : equivariantMaps ι R →ₗ[ℂ] Lp V 2 (cutoffMeasure χ) :=
  have h1 : ∀ φ ∈ equivariantMaps ι R, ContDiffOn ℝ 1 φ upperHalfPlaneSet := fun φ hφ =>
    hφ.2.of_le (by norm_num)
  have hd : ∀ φ ∈ equivariantMaps ι R, ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ φ z :=
    fun φ hφ z hz => ((h1 φ hφ).differentiableOn one_ne_zero).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  hχ.toLp (R := R) dz (fun φ hφ => (continuousOn_dz isOpen_upperHalfPlaneSet (h1 φ hφ)).1)
    (fun φ hφ φ' hφ' z hz => (dz_add (hd φ hφ z hz) (hd φ' hφ' z hz)).1)
    (fun c φ hφ z hz => (dz_const_smul c (hd φ hφ z hz)).1)

/-- **Projection**: an equivariant form is approximated, up to a holomorphic form, by exact ones. -/
theorem IsCutoff.exists_approx [FiniteDimensional ℂ V] (hχ : IsCutoff ι χ)
    (h : IsProperCocompact ι) {b : ℂ → V} (hb : ContinuousOn b upperHalfPlaneSet)
    (hbe : IsEquivariantForm ι R b) :
    ∃ (φ : ℕ → ℂ → V) (a : ℂ → V), (∀ n, φ n ∈ equivariantMaps ι R) ∧
      DifferentiableOn ℂ a upperHalfPlaneSet ∧
      (∀ K, IsCompact K → K ⊆ upperHalfPlaneSet →
        Tendsto (fun n => ∫⁻ z in K, ‖b z - dz (φ n) z - a z‖ₑ) atTop (𝓝 0)) ∧
      Tendsto (fun p : ℕ × ℕ => ∫ z, χ z * ‖dz (φ p.1) z - dz (φ p.2) z‖ ^ 2) atTop (𝓝 0) := by
  have := hχ.isFiniteMeasure
  borelize V
  set D := hχ.dzLp R with hD
  have hc : ∀ φ ∈ equivariantMaps ι R, ContinuousOn (dz φ) upperHalfPlaneSet := fun φ hφ =>
    (continuousOn_dz isOpen_upperHalfPlaneSet (hφ.2.of_le (by norm_num))).1
  have hDφ : ∀ φ : equivariantMaps ι R, D φ = (hχ.memLp (hc φ φ.2)).toLp := fun φ => rfl
  set B : Lp V 2 (cutoffMeasure χ) := (hχ.memLp hb).toLp with hB
  set K₁ := (LinearMap.range D).topologicalClosure with hK₁
  have : CompleteSpace K₁ := (LinearMap.range D).isClosed_topologicalClosure.completeSpace_coe
  set p : Lp V 2 (cutoffMeasure χ) := K₁.starProjection B with hp
  set r : Lp V 2 (cutoffMeasure χ) := B - p with hr
  have hrD : ∀ φ, inner ℂ (D φ) r = 0 := fun φ =>
    (K₁.sub_starProjection_mem_orthogonal B) _
      ((LinearMap.range D).le_topologicalClosure (LinearMap.mem_range_self D φ))
  obtain ⟨y, hy, hyp⟩ := mem_closure_iff_seq_limit.1
    (show p ∈ closure (LinearMap.range D : Set (Lp V 2 (cutoffMeasure χ))) from
      K₁.starProjection_apply_mem B)
  choose φ hφ using hy
  -- the limit form
  have hχc := hχ.hasCompactSupport.isCompact
  have hχU := hχ.tsupport_subset
  set G : ℂ → V := fun z => χ z • r z with hG
  have hGm : StronglyMeasurable G :=
    hχ.contDiff.continuous.stronglyMeasurable.smul (Lp.stronglyMeasurable r)
  have hGs : Function.support G ⊆ tsupport χ := fun z hz =>
    subset_tsupport _ fun hn => hz (by simp [hG, hn])
  have hint : ∀ F : ℂ → V, Integrable F (cutoffMeasure χ) →
      Integrable fun z => χ z • F z := fun F hF => by
    rw [cutoffMeasure, integrable_withDensity_iff_integrable_smul'
      hχ.contDiff.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)] at hF
    exact hF.congr (Eventually.of_forall fun z => by
      simp only [ENNReal.toReal_ofReal (hχ.nonneg z)])
  have hGi : Integrable G := hint r ((Lp.memLp r).integrable one_le_two)
  have hweak : ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ upperHalfPlaneSet → ∀ v : V,
      ∫ z, inner ℂ v (formSum ι R G z) * wirtingerBar ψ z = 0 := by
    intro ψ hψ hψc hψU v
    set η : ℂ → V := fun z => conj (ψ z) • v with hη
    have hηd : ContDiff ℝ ∞ η := (Complex.conjCLE.contDiff.comp hψ).smul contDiff_const
    have hηs : tsupport η ⊆ tsupport ψ := closure_mono fun z hz hn => hz (by simp [hη, hn])
    have hηc : HasCompactSupport η := hψc.of_isClosed_subset (isClosed_tsupport _) hηs
    have hdη : ∀ z, dz η z = conj (wirtingerBar ψ z) • v := fun z => by
      have hd := (hψ.differentiable (by simp)).differentiableAt (x := z)
      rw [(dz_smul_vec v (φ := fun z => conj (ψ z)) (Complex.conjCLE.differentiableAt.comp z hd)).1,
        (wirtinger_conj hd).1]
    have hη1 : ContDiff ℝ 1 η := hηd.of_le (by norm_num)
    have hdc : Continuous (dz η) :=
      continuousOn_univ.1 (continuousOn_dz isOpen_univ hη1.contDiffOn).1
    have hds : tsupport (dz η) ⊆ tsupport η := closure_minimal (fun z hz => by_contra fun hn =>
      hz (dz_of_notMem_tsupport hn).1) (isClosed_tsupport _)
    have e := integral_inner_formSum (R := R) h hχc hχU hGi hGs hdc
      (hηc.of_isClosed_subset (isClosed_tsupport _) hds) (hds.trans (hηs.trans hψU))
    have hu := h.isAffineEquivariant_periodize (R := R) hηd hηc (hηs.trans hψU)
    set u : equivariantMaps ι R := ⟨_, hu⟩ with hudef
    have e2 : ∫ z, inner ℂ (formSum ι R (dz η) z) (G z) = inner ℂ (D u) r := by
      rw [L2.inner_def]
      refine Eq.trans ?_ ((hχ.integral_cutoffMeasure fun z => inner ℂ (dz u z) (r z)).symm.trans
        (integral_congr_ae ?_))
      · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ upperHalfPlaneSet
        · simp only [hG, hudef, dz_periodize_eq_formSum h hη1 hηc (hηs.trans hψU) hz]
          rw [← Complex.coe_smul, inner_smul_right, Complex.real_smul]
        · simp [hG, image_eq_zero_of_notMem_tsupport fun hm => hz (hχU hm)]
      · filter_upwards [(hχ.memLp (hc u u.2)).coeFn_toLp] with z hz
        rw [hDφ, hz]
    rw [e2, hrD] at e
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) e
    simp only [hdη, inner_smul_left, conj_conj]
    ring
  have hAi : ∀ K, IsCompact K → K ⊆ upperHalfPlaneSet → IntegrableOn (formSum ι R G) K :=
    fun K hK hKU => by
      obtain ⟨C, hC, hle⟩ := exists_lintegral_formSum_le (R := R) h hK hKU hχc hχU
      exact ⟨aestronglyMeasurable_formSum h hK hKU hχc hχU hGm hGs,
        (hle G hGm hGs).trans_lt (ENNReal.mul_lt_top hC.lt_top hGi.2)⟩
  obtain ⟨P, -, hPh, -, haP, -⟩ := exists_harmonic_primitive (A := formSum ι R G) (B := fun _ => 0)
    ((locallyIntegrableOn_iff isOpen_upperHalfPlaneSet.isLocallyClosed).2
      fun K hKU hK => hAi K hK hKU)
    ((locallyIntegrableOn_iff isOpen_upperHalfPlaneSet.isLocallyClosed).2
      fun K _ hK => (integrableOn_zero : IntegrableOn (fun _ => (0 : V)) K volume))
    fun ψ h1 h2 h3 v => ⟨hweak ψ h1 h2 h3 v, by simp⟩
  refine ⟨fun n => φ n, dz P, fun n => (φ n).2, hPh, fun K hK hKU => ?_, ?_⟩
  · obtain ⟨C, hC, hle⟩ := exists_lintegral_formSum_le (R := R) h hK hKU hχc hχU
    set c := cutoffMeasure χ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with hcdef
    have hct : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    have hbound : ∀ n, ∫⁻ z in K, ‖b z - dz (φ n) z - dz P z‖ₑ ≤ C * (‖p - y n‖ₑ * c) := fun n => by
      have := FiniteDimensional.proper ℂ V
      have hF : ContinuousOn (fun z => b z - dz (φ n) z) upperHalfPlaneSet :=
        hb.sub (hc _ (φ n).2)
      set g : ℂ → V := upperHalfPlaneSet.indicator fun z => b z - dz (φ n) z with hg
      have hgx : ∀ z ∈ upperHalfPlaneSet, g z = b z - dz (φ n) z := fun z hz =>
        indicator_of_mem hz _
      have hgm : StronglyMeasurable g := (hF.measurable_piecewise continuousOn_const
        isOpen_upperHalfPlaneSet.measurableSet).stronglyMeasurable
      have hge : IsEquivariantForm ι R g := fun γ z hz => by
        rw [hgx _ (moebius_mem _ hz), hgx z hz, smul_sub, hbe γ z hz, map_sub,
          ((φ n).2.1.dz_moebius ((φ n).2.2.of_le (by norm_num)) γ hz).1]
      have hs : Function.support (fun z => χ z • g z) ⊆ tsupport χ := fun z hz =>
        subset_tsupport _ fun hn => hz (by simp [hn])
      have hs' : Function.support (fun z => χ z • g z - G z) ⊆ tsupport χ := fun z hz =>
        subset_tsupport _ fun hn => hz (by simp [hG, hn])
      have e1 : ∫⁻ z in K, ‖b z - dz (φ n) z - dz P z‖ₑ =
          ∫⁻ z in K, ‖formSum ι R (fun z => χ z • g z - G z) z‖ₑ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hKU haP,
          ae_restrict_mem hK.measurableSet] with z hz hzK
        rw [formSum_sub h hχc hχU hs hGs (hKU hzK), hχ.formSum_smul h hge (hKU hzK),
          hgx z (hKU hzK), hz]
      have e2 : ∫⁻ z, ‖χ z • g z - G z‖ₑ = eLpNorm (fun z => g z - r z) 1 (cutoffMeasure χ) := by
        rw [eLpNorm_one_eq_lintegral_enorm, hχ.lintegral_cutoffMeasure (q := fun z => ‖g z - r z‖ₑ)
          (hgm.sub (Lp.stronglyMeasurable r)).enorm.aemeasurable]
        refine lintegral_congr fun z => ?_
        rw [hG, ← smul_sub, enorm_smul, Real.enorm_of_nonneg (hχ.nonneg z)]
      have e3 : eLpNorm (fun z => g z - r z) 2 (cutoffMeasure χ) = ‖p - y n‖ₑ := by
        have e4 : p - y n = (B - D (φ n)) - r := by rw [hφ, hr]; abel
        rw [e4, Lp.enorm_def]
        refine eLpNorm_congr_ae ?_
        have hg' : ∀ᵐ z ∂cutoffMeasure χ, g z = b z - dz (φ n) z :=
          hχ.ae_cutoffMeasure (Eventually.of_forall fun z hz => hgx z (hχU hz))
        filter_upwards [hg', Lp.coeFn_sub (B - D (φ n)) r, Lp.coeFn_sub B (D (φ n)),
          (hχ.memLp hb).coeFn_toLp, (hχ.memLp (hc _ (φ n).2)).coeFn_toLp] with z h1 h2 h3 h4 h5
        rw [h1, h2, Pi.sub_apply, h3, Pi.sub_apply, hDφ, h5, hB, h4]
      rw [e1]
      refine (hle (fun z => χ z • g z - G z)
        ((hχ.contDiff.continuous.stronglyMeasurable.smul hgm).sub hGm) hs').trans ?_
      rw [e2, ← e3]
      exact mul_le_mul' le_rfl (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
        (hgm.sub (Lp.stronglyMeasurable r)).aestronglyMeasurable)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => zero_le) hbound
    have h0 : Tendsto (fun n => ‖p - y n‖ₑ) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := p)).sub hyp).enorm
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h0 (Or.inr hct)) (Or.inr hC)
  · have h0 : Tendsto (fun q : ℕ × ℕ => ‖y q.1 - y q.2‖ ^ 2) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using (((hyp.comp tendsto_fst).sub (hyp.comp tendsto_snd)).norm.pow 2)
    refine h0.congr fun q => ?_
    have hd : ∀ n, ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ (φ n : ℂ → V) z := fun n z hz =>
      ((φ n).2.2.differentiableOn (by norm_num)).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds hz)
    rw [← hφ, ← hφ, ← map_sub, hDφ, hχ.norm_toLp_sq (hc _ (φ q.1 - φ q.2).2)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ upperHalfPlaneSet
    · simp only
      congr 3
      have e1 := (dz_add (g := fun w => (-1 : ℂ) • (φ q.2 : ℂ → V) w) (hd q.1 z hz)
        ((hd q.2 z hz).const_smul (-1 : ℂ))).1
      have e2 := (dz_const_smul (-1) (hd q.2 z hz)).1
      rw [e2, neg_one_smul, ← sub_eq_add_neg] at e1
      rw [← e1]
      congr 1
      ext w
      simp [sub_eq_add_neg]
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχU hm)]

/-- A sequence of equivariant maps with convergent derivatives converges after subtraction of
invariant vectors. -/
theorem IsCutoff.exists_tendsto_sub [FiniteDimensional ℂ V] (h : IsProperCocompact ι)
    (hχ : IsCutoff ι χ) {φ : ℕ → ℂ → V} (hφ : ∀ n, φ n ∈ equivariantMaps ι R)
    (hcau : Tendsto (fun p : ℕ × ℕ => ∫ z, χ z * ‖dz (φ p.1) z - dz (φ p.2) z‖ ^ 2) atTop
      (𝓝 0)) :
    ∃ v : ℕ → V, (∀ n γ, R γ (v n) = v n) ∧ ∀ L, IsCompact L → L ⊆ upperHalfPlaneSet →
      Tendsto (fun p : ℕ × ℕ => ∫⁻ z in L, ‖φ p.1 z - v p.1 - (φ p.2 z - v p.2)‖ₑ) atTop
        (𝓝 0) := by
  have hU := isOpen_upperHalfPlaneSet
  let V₀ : Submodule ℂ V := ⨅ γ, LinearMap.ker ((R γ).toLinearEquiv.toLinearMap - LinearMap.id)
  have hV₀ : ∀ v, v ∈ V₀ ↔ ∀ γ, R γ v = v := fun v => by
    simp [V₀, Submodule.mem_iInf, sub_eq_zero]
  set B := Metric.closedBall I (1 / 2) with hBdef
  have hB : B ⊆ upperHalfPlaneSet := fun z hz => by
    have h1 := (abs_im_le_norm (z - I)).trans (mem_closedBall_iff_norm.1 hz)
    rw [sub_im, I_im, abs_le] at h1
    exact show 0 < z.im by linarith [h1.1]
  have hBc : IsCompact B := isCompact_closedBall _ _
  set m := (volume B).toReal with hm
  have hm0 : 0 < m := ENNReal.toReal_pos (Metric.measure_closedBall_pos volume I (by norm_num)).ne'
    hBc.measure_ne_top
  have hi : ∀ n, IntegrableOn (φ n) B := fun n =>
    ((hφ n).2.continuousOn.mono hB).integrableOn_compact hBc
  refine ⟨fun n => V₀.starProjection ((m : ℂ)⁻¹ • ∫ z in B, φ n z), fun n => (hV₀ _).1
    (V₀.starProjection_apply_mem _), fun L hL hLU => ?_⟩
  have hLB := hL.union hBc
  have hLBU : L ∪ B ⊆ upperHalfPlaneSet := union_subset hLU hB
  obtain ⟨K, C, hK, hKU, hC, hP⟩ := exists_lintegral_enorm_sub_sq_le_fderiv (ι := ι) R hLB hLBU
  obtain ⟨C₁, hC₁, h1⟩ := hχ.exists_setIntegral_fderiv_le (R := R) h hK hKU
  set ψ : ℕ × ℕ → ℂ → V := fun p w => φ p.1 w + (-1 : ℂ) • φ p.2 w with hψ
  have hψm : ∀ p, ψ p ∈ equivariantMaps ι R := fun p =>
    add_mem (hφ p.1) ((equivariantMaps ι R).smul_mem (-1) (hφ p.2))
  have hψd : ∀ p, ContDiffOn ℝ 1 (ψ p) upperHalfPlaneSet := fun p => (hψm p).2.of_le (by norm_num)
  choose v hv hle using fun p => hP (ψ p) (hψm p).1 (hψd p)
  have hcont : ∀ p, ContinuousOn (fun z => ψ p z - v p) (L ∪ B) := fun p =>
    ((hψd p).continuousOn.sub continuousOn_const).mono hLBU
  -- convergence in square mean, up to invariant vectors
  have hlim : Tendsto (fun p => ∫⁻ z in L ∪ B, ‖ψ p z - v p‖ₑ) atTop (𝓝 0) := by
    refine tendsto_lintegral_of_sq hLB.measure_lt_top.ne
      (fun p => (hcont p).integrableOn_compact hLB)
      (fun p => ((hcont p).norm.pow 2).integrableOn_compact hLB)
      (squeeze_zero (fun p => integral_nonneg fun z => sq_nonneg _) (fun p => ?_)
        (by simpa using hcau.const_mul (C.toReal * C₁)))
    have hfd := ((hψd p).continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
    have a1 : ∀ {F : Type _} [NormedAddCommGroup F] {K : Set ℂ} {f : ℂ → F},
        IntegrableOn (fun z => ‖f z‖ ^ 2) K →
        ∫⁻ z in K, ‖f z‖ₑ ^ 2 = ENNReal.ofReal (∫ z in K, ‖f z‖ ^ 2) := fun hf => by
      rw [ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun z => sq_nonneg _)]
      exact lintegral_congr fun z => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have h2 := hle p
    rw [a1 (((hcont p).norm.pow 2).integrableOn_compact hLB),
      a1 ((hfd.norm.pow 2).integrableOn_compact hK), ← ENNReal.ofReal_toReal hC,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
      (integral_nonneg fun z => sq_nonneg _))).1 h2
    have h4 := h1 (ψ p) (hψm p).1 (hψm p).2
    rw [← hχ.integral_norm_dz_eq h (hψm p).1 (hψm p).2] at h4
    refine h3.trans ((mul_le_mul_of_nonneg_left h4 ENNReal.toReal_nonneg).trans_eq ?_)
    rw [mul_assoc]
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ upperHalfPlaneSet
    · have := (dz_add_smul ((hφ p.1).2.of_le (by norm_num)) ((hφ p.2).2.of_le (by norm_num))
        (-1) hz).1
      rw [neg_one_smul, ← sub_eq_add_neg] at this
      simp only [hψ, this]
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
  -- the invariant vectors are the means
  set u : ℕ → V := fun n => V₀.starProjection ((m : ℂ)⁻¹ • ∫ z in B, φ n z) with hu
  have hmean : ∀ p, ‖v p - (u p.1 - u p.2)‖ₑ ≤ ENNReal.ofReal m⁻¹ * ∫⁻ z in B, ‖ψ p z - v p‖ₑ :=
    fun p => by
    have hiψ : IntegrableOn (ψ p) B := (hi p.1).add ((hi p.2).smul (-1 : ℂ))
    have hiv : IntegrableOn (fun _ : ℂ => v p) B :=
      continuousOn_const.integrableOn_compact hBc
    have e2 : (m : ℂ)⁻¹ • ∫ z in B, (ψ p z - v p) =
        (m : ℂ)⁻¹ • (∫ z in B, φ p.1 z) - (m : ℂ)⁻¹ • (∫ z in B, φ p.2 z) - v p := by
      have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      have e3 : ∫ z in B, ψ p z = (∫ z in B, φ p.1 z) - ∫ z in B, φ p.2 z := by
        rw [← integral_sub (hi p.1) (hi p.2)]
        exact integral_congr_ae (Eventually.of_forall fun z => by simp [hψ, sub_eq_add_neg])
      rw [integral_sub hiψ hiv, setIntegral_const, e3, smul_sub, smul_sub, measureReal_def, ← hm,
        ← Complex.coe_smul, smul_smul, inv_mul_cancel₀ hmc, one_smul]
    have e1 : v p - (u p.1 - u p.2) =
        -V₀.starProjection ((m : ℂ)⁻¹ • ∫ z in B, (ψ p z - v p)) := by
      rw [e2, map_sub, map_sub, V₀.starProjection_eq_self_iff.2 ((hV₀ _).2 (hv p))]
      simp only [hu]
      abel
    rw [e1, enorm_neg]
    have h5 : ‖V₀.starProjection ((m : ℂ)⁻¹ • ∫ z in B, (ψ p z - v p))‖ₑ ≤
        ‖(m : ℂ)⁻¹ • ∫ z in B, (ψ p z - v p)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (V₀.norm_starProjection_apply_le _)
    refine h5.trans ?_
    rw [enorm_smul]
    refine mul_le_mul' (le_of_eq ?_) (enorm_integral_le_lintegral_enorm _)
    rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm0.le]
  have hlimB : Tendsto (fun p => ENNReal.ofReal m⁻¹ * ∫⁻ z in B, ‖ψ p z - v p‖ₑ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal m⁻¹)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
        fun p => lintegral_mono_set subset_union_right) (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun p =>
    (∫⁻ z in L ∪ B, ‖ψ p z - v p‖ₑ) + ENNReal.ofReal m⁻¹ * (∫⁻ z in B, ‖ψ p z - v p‖ₑ) * volume L)
    (by simpa using hlim.add (ENNReal.Tendsto.mul_const hlimB (Or.inr hL.measure_ne_top)))
    (fun _ => zero_le) fun p => ?_
  calc ∫⁻ z in L, ‖φ p.1 z - u p.1 - (φ p.2 z - u p.2)‖ₑ
      ≤ ∫⁻ z in L, (‖ψ p z - v p‖ₑ + ‖v p - (u p.1 - u p.2)‖ₑ) := lintegral_mono fun z => by
        refine le_trans (le_of_eq ?_) (enorm_add_le _ _)
        congr 1
        simp only [hψ, neg_one_smul]
        abel
    _ = (∫⁻ z in L, ‖ψ p z - v p‖ₑ) + ‖v p - (u p.1 - u p.2)‖ₑ * volume L := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ _ := add_le_add (lintegral_mono_set subset_union_left) (mul_le_mul' (hmean p) le_rfl)

/-- **The Hodge decomposition of an equivariant form** `b dz = ∂x + a dz`. -/
theorem exists_eq_dz_add [FiniteDimensional ℂ V] (h : IsProperCocompact ι) {b : ℂ → V}
    (hb : ContDiffOn ℝ ∞ b upperHalfPlaneSet) (hbe : IsEquivariantForm ι R b) :
    ∃ x a : ℂ → V, x ∈ equivariantMaps ι R ∧ DifferentiableOn ℂ a upperHalfPlaneSet ∧
      ∀ z ∈ upperHalfPlaneSet, b z = dz x z + a z := by
  have hU := isOpen_upperHalfPlaneSet
  obtain ⟨χ, hχ₁, hχ₂, hχ₃, hχ₄, hχ₅⟩ := h.exists_cutoff
  have hχ : IsCutoff ι χ := ⟨hχ₁, hχ₂, hχ₃, hχ₄, hχ₅⟩
  obtain ⟨φ₀, a, hφ₀, ha, hlim, hcau⟩ := hχ.exists_approx h hb.continuousOn hbe
  obtain ⟨v, hv, hsub⟩ := hχ.exists_tendsto_sub h hφ₀ hcau
  set φ : ℕ → ℂ → V := fun n z => φ₀ n z - v n with hφdef
  have hφ : ∀ n, φ n ∈ equivariantMaps ι R := fun n => ⟨fun γ z hz => by
    simp only [hφdef, (hφ₀ n).1 γ z hz, map_sub, hv n γ, Pi.zero_apply, zero_add],
    (hφ₀ n).2.sub contDiffOn_const⟩
  have hφe : ∀ n, dz (φ n) = dz (φ₀ n) := fun n => by
    ext z
    simp only [hφdef, dz, fderiv_sub_const]
  simp only [← hφe] at hlim hcau
  have hφd : ∀ n, ContDiffOn ℝ ∞ (φ n) upperHalfPlaneSet := fun n => (hφ n).2
  have hφz : ∀ n, ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ (φ n) z := fun n z hz =>
    ((hφd n).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have hdc : ∀ n, ContinuousOn (dz (φ n)) upperHalfPlaneSet ∧
      ContinuousOn (dzbar (φ n)) upperHalfPlaneSet := fun n =>
    continuousOn_dz hU ((hφd n).of_le (by norm_num))
  have has : ContDiffOn ℝ ∞ a upperHalfPlaneSet :=
    ((ha.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ
  -- the differences of the derivatives are small
  have hsmall : ∀ K, IsCompact K → K ⊆ upperHalfPlaneSet →
      Tendsto (fun p : ℕ × ℕ => ∫⁻ z in K, ‖dzbar (φ p.1) z - dzbar (φ p.2) z‖ₑ) atTop (𝓝 0) := by
    intro K hK hKU
    obtain ⟨C, hC, hle⟩ := hχ.exists_setIntegral_le (V := V) h hK hKU
    have hc : ∀ p : ℕ × ℕ,
        ContinuousOn (fun z => dzbar (φ p.1) z - dzbar (φ p.2) z) upperHalfPlaneSet := fun p =>
      (hdc p.1).2.sub (hdc p.2).2
    refine tendsto_lintegral_of_sq hK.measure_lt_top.ne
      (fun p => ((hc p).mono hKU).integrableOn_compact hK)
      (fun p => (((hc p).mono hKU).norm.pow 2).integrableOn_compact hK)
      (squeeze_zero (fun p => integral_nonneg fun z => sq_nonneg _) (fun p => ?_)
        (by simpa using hcau.const_mul C))
    set x : ℂ → V := fun w => φ p.1 w + (-1 : ℂ) • φ p.2 w with hx
    have hxm : x ∈ equivariantMaps ι R :=
      add_mem (hφ p.1) ((equivariantMaps ι R).smul_mem (-1) (hφ p.2))
    have e : ∀ z ∈ upperHalfPlaneSet, dz x z = dz (φ p.1) z - dz (φ p.2) z ∧
        dzbar x z = dzbar (φ p.1) z - dzbar (φ p.2) z := fun z hz => by
      have := dz_add_smul ((hφd p.1).of_le (by norm_num)) ((hφd p.2).of_le (by norm_num))
        (-1) hz
      rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    have h1 := hle _ (hc p) fun γ z hz => by
      rw [← (e z hz).2, ← (e _ (moebius_mem _ hz)).2, ← RCLike.norm_conj, ← norm_smul,
        (hxm.1.dz_moebius (hxm.2.of_le (by norm_num)) γ hz).2, LinearIsometryEquiv.norm_map]
    refine h1.trans_eq ?_
    congr 1
    have e2 : ∀ {F G : ℂ → V}, (∀ z ∈ upperHalfPlaneSet, F z = G z) →
        ∫ z, χ z * ‖F z‖ ^ 2 = ∫ z, χ z * ‖G z‖ ^ 2 := fun hFG =>
      integral_congr_ae (Eventually.of_forall fun z => by
        by_cases hz : z ∈ upperHalfPlaneSet
        · simp only [hFG z hz]
        · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)])
    rw [← e2 fun z hz => (e z hz).2, ← e2 fun z hz => (e z hz).1,
      hχ.integral_norm_dz_eq h hxm.1 hxm.2]
  -- the limit, in coordinates
  set e := stdOrthonormalBasis ℂ V with he
  have hnorm : ∀ i (v : V), ‖inner ℂ v (e i)‖ₑ ≤ ‖v‖ₑ := fun i v => by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans_eq (by simp))
  have hw : ∀ i n, ∀ z ∈ upperHalfPlaneSet,
      wirtinger (fun w => inner ℂ (φ n w) (e i)) z = inner ℂ (dzbar (φ n) z) (e i) ∧
      wirtingerBar (fun w => inner ℂ (φ n w) (e i)) z = inner ℂ (dz (φ n) z) (e i) :=
    fun i n z hz => by
      have h1 := wirtinger_inner (hφz n z hz) (differentiableAt_const (e i) (x := z))
      have h0 : dz (fun _ : ℂ => e i) z = 0 ∧ dzbar (fun _ : ℂ => e i) z = 0 := by
        simp [dz, dzbar]
      rwa [h0.1, h0.2, inner_zero_right, add_zero, add_zero] at h1
  have hlimi : ∀ i, ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, wirtingerBar g z = inner ℂ (b z - a z) (e i)) ∧
      ∀ K, IsCompact K → K ⊆ upperHalfPlaneSet →
        Tendsto (fun n => ∫⁻ z in K, ‖inner ℂ (φ n z) (e i) - g z‖ₑ) atTop (𝓝 0) := fun i => by
    refine exists_contDiffOn_limit hU (fun n => (hφd n).inner ℂ contDiffOn_const)
      ((hb.sub has).inner ℂ contDiffOn_const) (fun K hK hKU => ?_) (fun K hK hKU => ?_)
      fun K hK hKU => ?_
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim K hK hKU)
        (fun _ => zero_le) fun n => setLIntegral_mono_ae' hK.measurableSet
          (Eventually.of_forall fun z hz => ?_)
      rw [(hw i n z (hKU hz)).2, ← inner_sub_left, ← enorm_neg (b z - dz (φ n) z - a z)]
      exact (hnorm i _).trans_eq (by congr 1; abel)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsmall K hK hKU)
        (fun _ => zero_le) fun p => setLIntegral_mono_ae' hK.measurableSet
          (Eventually.of_forall fun z hz => ?_)
      rw [(hw i p.1 z (hKU hz)).1, (hw i p.2 z (hKU hz)).1, ← inner_sub_left]
      exact hnorm i _
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsub K hK hKU)
        (fun _ => zero_le) fun p => lintegral_mono fun z => ?_
      rw [← inner_sub_left]
      exact hnorm i _
  choose g hg hgbar hglim using hlimi
  set x : ℂ → V := fun z => ∑ i, conj (g i z) • e i with hx
  have hxd : ContDiffOn ℝ ∞ x upperHalfPlaneSet := ContDiffOn.sum fun i _ =>
    (Complex.conjCLE.contDiff.comp_contDiffOn (hg i)).smul contDiffOn_const
  have hxlim : ∀ K, IsCompact K → K ⊆ upperHalfPlaneSet →
      Tendsto (fun n => ∫⁻ z in K, ‖φ n z - x z‖ₑ) atTop (𝓝 0) := fun K hK hKU => by
    have hsum : Tendsto (fun n => ∑ i, ∫⁻ z in K, ‖inner ℂ (φ n z) (e i) - g i z‖ₑ) atTop
        (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ => hglim i K hK hKU
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => ?_
    have hm : ∀ i, AEMeasurable (fun z => ‖inner ℂ (φ n z) (e i) - g i z‖ₑ) (volume.restrict K) :=
      fun i => (((((hφd n).continuousOn.inner continuousOn_const).sub (hg i).continuousOn).mono
        hKU).aestronglyMeasurable hK.measurableSet).enorm
    rw [← lintegral_finsetSum' _ fun i _ => hm i]
    refine lintegral_mono fun z => ?_
    have e1 : φ n z - x z = ∑ i, conj (inner ℂ (φ n z) (e i) - g i z) • e i := by
      conv_lhs => rw [← e.sum_repr' (φ n z)]
      simp only [hx, map_sub, inner_conj_symm, sub_smul, Finset.sum_sub_distrib]
    rw [e1]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
    rw [enorm_smul, ← ofReal_norm (e i), e.norm_eq_one, ENNReal.ofReal_one, mul_one,
      RCLike.enorm_conj]
  refine ⟨x, a, ⟨fun γ z hz => ?_, hxd⟩, ha, fun z hz => ?_⟩
  · obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
    have hBK : Metric.ball z r ⊆ Metric.closedBall z r := Metric.ball_subset_closedBall
    have hK := isCompact_closedBall z r
    have hmc := (contDiffOn_moebius (ι γ)).continuousOn
    have hK' : IsCompact (moebius (ι γ) '' Metric.closedBall z r) :=
      hK.image_of_continuousOn (hmc.mono hrU)
    have hK'U : moebius (ι γ) '' Metric.closedBall z r ⊆ upperHalfPlaneSet :=
      image_subset_iff.2 fun w hw => moebius_mem _ (hrU hw)
    obtain ⟨C, hC, hle⟩ := exists_setLIntegral_comp_moebius_le (ι γ) hK hrU hK'.measurableSet hK'U
      fun w hw => mem_image_of_mem _ hw
    have hcomp : ∀ {F : ℂ → V}, ContinuousOn F upperHalfPlaneSet →
        ContinuousOn (fun w => F (moebius (ι γ) w)) (Metric.ball z r) := fun hF =>
      (hF.comp hmc fun w hw => moebius_mem _ hw).mono (hBK.trans hrU)
    have key := eqOn_of_tendsto_lintegral (f := fun n w => φ n (moebius (ι γ) w))
      (g := fun w => x (moebius (ι γ) w)) (g' := fun w => R γ (x w)) Metric.isOpen_ball
      (fun n => hcomp (hφd n).continuousOn) (hcomp hxd.continuousOn)
      ((R γ).continuous.comp_continuousOn (hxd.continuousOn.mono (hBK.trans hrU)))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.Tendsto.const_mul (hxlim _ hK' hK'U) (Or.inr hC))
        (fun _ => zero_le) fun n => (lintegral_mono_set hBK).trans
          (hle fun w => ‖φ n w - x w‖ₑ))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hxlim _ hK hrU)
        (fun _ => zero_le) fun n => (lintegral_mono_set hBK).trans
          (setLIntegral_mono_ae' hK.measurableSet (Eventually.of_forall fun w hw => le_of_eq (by
            rw [(hφ n).1 γ w (hrU hw), Pi.zero_apply, zero_add, ← map_sub, ← ofReal_norm,
              LinearIsometryEquiv.norm_map, ofReal_norm]))))
    rw [Pi.zero_apply, zero_add]
    exact key (Metric.mem_ball_self hr)
  · have hgd : ∀ i, DifferentiableAt ℝ (g i) z := fun i =>
      ((hg i).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have e1 : dz x z = ∑ i, inner ℂ (e i) (b z - a z) • e i := by
      have h1 : ∀ i, dz (fun w => conj (g i w) • e i) z =
          inner ℂ (e i) (b z - a z) • e i := fun i => by
        rw [(dz_smul_vec (e i) (φ := fun w => conj (g i w))
          (Complex.conjCLE.differentiableAt.comp z (hgd i))).1, (wirtinger_conj (hgd i)).1,
          hgbar i z hz, inner_conj_symm]
      have h2 : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (fun w => conj (g i w) • e i) z := fun i _ =>
        (Complex.conjCLE.differentiableAt.comp z (hgd i)).smul_const (e i)
      simp only [← h1, dz, hx, fderiv_fun_sum h2, FunLike.coe_sum, Finset.sum_apply,
        Finset.smul_sum, ← Finset.sum_sub_distrib]
    rw [e1, e.sum_repr', sub_add_cancel]

end FurtherTheory.Faithful
