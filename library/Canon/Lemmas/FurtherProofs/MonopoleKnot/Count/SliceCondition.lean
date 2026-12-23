/-
Functions of the slices of a neck as conditions on monopoles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Condition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CompactCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.ParallelMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Superposition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Trace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Breaks
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.NeckTerm

/-!
# Functions of the slices as conditions

On a neck of a four-manifold a field is a path of pairs on the slice, and for fields of class `L²_1`
this path is continuous in `L²`.  So the mean over the time of an invariant function of the slices
is a condition on monopoles, in particular the clocks of the ends.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_trace`: fields are continuous paths.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.isCondition_integral`: means are conditions.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.isCondition_clock`: clocks are conditions.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

private theorem norm_spatial_le (q : SlicePair) :
    ‖(toLp 2 (toLp 2 (0, q.fst.snd), q.snd) : SlicePair)‖ ≤ ‖q‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2]
  change ‖(0 : ℝ)‖ ^ 2 + ‖q.fst.snd‖ ^ 2 + ‖q.snd‖ ^ 2 ≤ _
  rw [norm_zero]
  nlinarith [sq_nonneg ‖q.fst.fst‖]

/-- The one-form and the spinor of a triple on a slice. -/
private def spatial : SlicePair →L[ℝ] SlicePair :=
  LinearMap.mkContinuous
    { toFun q := toLp 2 (toLp 2 (0, q.fst.snd), q.snd)
      map_add' p q := congrArg
        (fun r : ℝ => (toLp 2 (toLp 2 (r, p.fst.snd + q.fst.snd), p.snd + q.snd) : SlicePair))
        (add_zero (0 : ℝ)).symm
      map_smul' c q := congrArg
        (fun r : ℝ => (toLp 2 (toLp 2 (r, c • q.fst.snd), c • q.snd) : SlicePair))
        (mul_zero c).symm } 1 fun q => (norm_spatial_le q).trans_eq (one_mul _).symm

/-- **Paths of pairs on a slice.**  Pairs of class `L²_1` on the cylinder are continuous paths in
`L²` of the slice. -/
private theorem SliceDatum.exists_trace (D : SliceDatum) (K : Set ℝ) [CompactSpace K] :
    ∃ P : D.spinc.pairs.jets →L[ℝ] C(K, Lp SlicePair 2 D.metric.volume), ∀ J u,
      D.spinc.pairs.IsJet J.1 u → ∀ t : K, P J t =ᵐ[D.metric.volume]
        fun y => spatial (slicePair (u (t, y))) :=
  IsParallel.exists_trace (L := (slicePair.toContinuousLinearEquiv : PairSpace →L[ℝ] SlicePair))
    D.isParallel_slicePair spatial K

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {T : MetricFrame I M 4} {S : SpincBundle T}

namespace SpincBundle.Neck

omit [T2Space M] in
/-- The bundles of pairs are identified on a neck. -/
theorem isIdentification_pairs (N : S.Neck) :
    N.datum.spinc.pairs.IsIdentification S.pairs N.map :=
  (N.isIdentification_plus.toIsIdentification.trivial (V := ℝ)).forms.prod N.isIdentification_plus

omit [T2Space M] in
private theorem toSection_slice (N : S.Neck) (v : M → PairSpace) (t : ℝ) (y : N.datum.Slice) :
    N.datum.toSection (0, N.slice v t) y = spatial (slicePair (v (N.map (t, y)))) := by
  rw [← N.toPath_time_slice v (t, y)]
  rfl

/-- **Cut-offs on the times of a neck.** -/
theorem exists_isSharedCutoff (N : S.Neck) {K : Set ℝ} (hK : IsCompact K) (hKN : K ⊆ N.times) :
    ∃ (χ : ℝ → ℝ) (δ : ℝ) (χ' : M → ℝ), (∀ t ∈ K, χ t = 1) ∧
      HasCompactSupport (fun p : ℝ × N.datum.Slice => χ p.1) ∧
      N.datum.metric.cylinder.IsSharedCutoff T N.map δ (fun p : ℝ × N.datum.Slice => χ p.1) χ' := by
  obtain ⟨L, hL, hKL, hLN⟩ := exists_compact_between hK N.isOpen_times hKN
  obtain ⟨χ, h1, h2, h3⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ℝ)
    hK.isClosed hKL
  have hs : tsupport (fun p : ℝ × N.datum.Slice => χ p.1) ⊆ L ×ˢ univ :=
    closure_minimal (fun p hp => ⟨by_contra fun h => hp (h2 _ h), mem_univ _⟩)
      (hL.isClosed.prod isClosed_univ)
  have hc : IsCompact (tsupport fun p : ℝ × N.datum.Slice => χ p.1) :=
    (hL.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _) hs
  obtain ⟨δ, χ', h⟩ := N.isIdentification_plus.toIsIdentification.exists_isSharedCutoff
    (χ := fun p : ℝ × N.datum.Slice => χ p.1) (χ.contMDiff.comp contMDiff_fst) hc
    (hs.trans fun p hp => N.source_map ▸ ⟨hLN hp.1, trivial⟩) fun p => by
      rw [abs_of_nonneg (h3 _).1]
      exact (h3 _).2
  exact ⟨χ, δ, χ', fun t ht => h1.self_of_nhdsSet t ht, hc, h⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Fields on a neck are continuous paths** in `L²` of the slice. -/
theorem exists_trace (N : S.Neck) {K : Set ℝ} [CompactSpace K] (hKN : K ⊆ N.times) :
    ∃ P : S.pairs.jets →L[ℝ] C(K, Lp SlicePair 2 N.datum.metric.volume),
      (∀ J w, S.pairs.IsJet J.1 w → ∀ t : K,
        P J t =ᵐ[N.datum.metric.volume] N.datum.toSection (0, N.slice w t)) ∧
      ∀ v, S.pairs.IsSmooth v → ∃ a : C(K, Lp SlicePair 2 N.datum.metric.volume), ∀ t : K,
        a t =ᵐ[N.datum.metric.volume] N.datum.toSection (0, N.slice v t) := by
  obtain ⟨χ, δ, χ', h1, hc, h⟩ :=
    N.exists_isSharedCutoff (isCompact_iff_compactSpace.2 inferInstance) hKN
  obtain ⟨P, hP⟩ := N.datum.exists_trace K
  have h2 (v : M → PairSpace) (t : K) (y : N.datum.Slice) :
      spatial (slicePair (χ t • v (N.map (t, y)))) = N.datum.toSection (0, N.slice v t) y := by
    rw [h1 t t.2, one_smul, toSection_slice]
  refine ⟨P ∘L h.cutJets N.isIdentification_pairs, fun J w hJ t => ?_, fun v hv => ?_⟩
  · exact (hP _ _ (h.isJet_cutJets N.isIdentification_pairs hJ) t).trans (ae_of_all _ (h2 w t))
  · obtain ⟨J, hJ⟩ :=
      (h.isSmooth_smul_comp N.isIdentification_pairs hv).exists_isJet hc.smul_right
    exact ⟨P J, fun t => (hP J _ hJ t).trans (ae_of_all _ (h2 v t))⟩

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The mean of an invariant function as a function of the path in `L²`. -/
private theorem exists_contDiff_integral (N : S.Neck)
    {f : MonopoleFloer.Field N.datum.Slice → ℝ} (hf : N.datum.IsInvariantFunction f)
    (μ : Measure ℝ) [IsFiniteMeasure μ] {K : Set ℝ} [CompactSpace K] (hKN : K ⊆ N.times)
    (hμ : μ Kᶜ = 0) : ∃ c : C(K, Lp SlicePair 2 N.datum.metric.volume) → ℝ, ContDiff ℝ 2 c ∧
      ∀ v a, S.pairs.IsSmooth v →
        (∀ t : K, a t =ᵐ[N.datum.metric.volume] N.datum.toSection (0, N.slice v t)) →
          ∫ t, f (N.slice v t) ∂μ = c a := by
  obtain ⟨c, hc, hfc⟩ := hf.exists_contDiff
  have hK : MeasurableSet K := (isCompact_iff_compactSpace.2 inferInstance).measurableSet
  refine ⟨_, contDiff_integral_comp (μ.comap ((↑) : K → ℝ)) (n := 2) hc, fun v a hv ha => ?_⟩
  refine (congrArg (fun ν => ∫ t, f (N.slice v t) ∂ν)
    (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ)).symm).trans ?_
  rw [← integral_subtype_comap hK]
  exact integral_congr_ae (ae_of_all _ fun t =>
    hfc _ (isSmoothField_slice hv (hKN t.2)) _ (ha t))

/-- **Means of functions of the slices are conditions.** -/
theorem isCondition_integral (N : S.Neck)
    {f : MonopoleFloer.Field N.datum.Slice → ℝ} (hf : N.datum.IsInvariantFunction f)
    (μ : Measure ℝ) [IsFiniteMeasure μ] {K : Set ℝ} (hK : IsCompact K) (hKN : K ⊆ N.times)
    (hμ : μ Kᶜ = 0) (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
    S.theory.IsCondition fun (_ : Λ) v => ∫ t, f (N.slice v t) ∂μ := by
  have := isCompact_iff_compactSpace.1 hK
  obtain ⟨c, hc, hcf⟩ := N.exists_contDiff_integral hf μ hKN hμ
  obtain ⟨P, hP, hPv⟩ := N.exists_trace hKN
  refine ⟨fun {A B} _ hA hAB => ?_, fun {A} hA => ?_, N.map '' (K ×ˢ univ),
    (hK.prod isCompact_univ).image_of_continuousOn (N.map.continuousOn.mono fun p hp =>
      N.source_map ▸ ⟨hKN hp.1, trivial⟩), fun l A hA ε hε => ?_⟩
  · obtain ⟨g, hg, hg1, rfl⟩ := hAB
    have hμK : ∀ᵐ t ∂μ, t ∈ K := mem_ae_iff.2 hμ
    refine integral_congr_ae (hμK.mono fun t ht => ?_)
    have h1 : (fun y => g (N.map (t, y))) ∈ gaugeGroup N.datum.Slice :=
      ⟨fun z => (hg _).comp z ((N.isIdentification_plus.toIsIdentification.contMDiffAt
        (N.source_map ▸ ⟨hKN ht, trivial⟩ : (t, z) ∈ N.map.source)).comp z
          (contMDiffAt_const.prodMk contMDiffAt_id)), fun z => hg1 _⟩
    simp only [slice_gauge hg (hKN ht), hf.apply_gaugeField (isSmoothField_slice hA.1 (hKN ht)) h1]
  · obtain ⟨a, ha⟩ := hPv A hA.1
    refine ⟨fun y => c (a + P y.2), hc.comp (contDiff_const.add (P.contDiff.comp contDiff_snd)),
      fun l J w hJ => hcf _ _ (hA.1.add hJ.isSmooth) fun t => ?_⟩
    filter_upwards [Lp.coeFn_add (a t) (P J t), ha t, hP J w hJ t] with y h1 h2 h3
    refine h1.trans ((congrArg₂ (· + ·) h2 h3).trans ?_)
    simp only [toSection_slice, ← map_add]
    rfl
  · obtain ⟨a, ha⟩ := hPv A hA.1
    obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 (hc.continuous.continuousAt (x := a)) ε hε
    set r : ℝ := (measureUnivNNReal N.datum.metric.volume : ℝ) ^ ((2 : ENNReal).toReal⁻¹)
    have hr : 0 ≤ r := by positivity
    refine ⟨η / (r + 1), by positivity, fun l' A' hA' _ hx => ?_⟩
    obtain ⟨a', ha'⟩ := hPv A' hA'.1
    rw [hcf A' a' hA'.1 ha', hcf A a hA.1 ha]
    refine h (lt_of_le_of_lt ((ContinuousMap.dist_le (C := r * (η / (r + 1))) (by positivity)).2
      fun t => ?_) ?_)
    · rw [dist_eq_norm]
      refine Lp.norm_le_of_ae_bound (by positivity) ?_
      filter_upwards [Lp.coeFn_sub (a' t) (a t), ha' t, ha t] with y h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, toSection_slice, toSection_slice, ← map_sub, ← map_sub]
      exact (norm_spatial_le _).trans ((slicePair.norm_map _).trans_le
        (hx _ ⟨(t, y), ⟨t.2, trivial⟩, rfl⟩).le)
    · rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
      exact mul_lt_mul_of_pos_left (lt_add_one r) hη

end SpincBundle.Neck

/-- **Clocks are conditions.** -/
theorem SpincBundle.Ends.isCondition_clock [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε) {k : κ}
    {f : MonopoleFloer.Field (N k).Slice → ℝ} (hf : (N k).IsInvariantFunction f) {ρ R : ℝ}
    (hR : ρ < R) (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
    S.theory.IsCondition fun (_ : Λ) v => W.clock f ρ R v := by
  have hw : Continuous fun t => window ρ (t - R) :=
    contDiff_window.continuous.comp (continuous_id.sub continuous_const)
  have h0 {t : ℝ} (ht : t ∉ Icc (R - ρ) (R + ρ)) : window ρ (t - R) = 0 :=
    window_eq_zero (not_lt.1 fun h =>
      ht ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩)
  have hε : ε k ≠ 0 := left_ne_zero_of_mul_eq_one (W.sign_mul_self k)
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (ε k) hε
  let ν : Measure ℝ := volume.withDensity fun t => (window ρ (t - R)).toNNReal
  have hν : ν (Icc (R - ρ) (R + ρ))ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl]
    exact setLIntegral_eq_zero measurableSet_Icc.compl fun t ht => by simp [h0 ht]
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal
    (hw.integrable_of_hasCompactSupport (.intro isCompact_Icc fun t ht => h0 ht)).2
  convert (W.toEnd k).toNeck.isCondition_integral hf (ν.map e.toMeasurableEquiv)
    (K := e '' Icc (R - ρ) (R + ρ)) (isCompact_Icc.image e.continuous) ?_ ?_ Λ using 3 with l v
  · rw [integral_map_equiv]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
      (integral_withDensity_eq_integral_smul hw.measurable.real_toNNReal _).symm
    exact congrArg (· * _) (Real.coe_toNNReal _ (window_nonneg _)).symm
  · rintro _ ⟨t, ht, rfl⟩
    change 0 < ε k * (ε k * t)
    rw [← mul_assoc, W.sign_mul_self, one_mul]
    linarith [ht.1]
  · rw [MeasurableEquiv.map_apply]
    exact measure_mono_null (t := (Icc (R - ρ) (R + ρ))ᶜ)
      (fun t ht h => ht (mem_image_of_mem e h)) hν

end FurtherProofs.MonopoleKnot
