/-
The smooth sections of a metric bundle over a closed orbifold in finitely many charts.
-/
import Canon.Lemmas.Analysis.DiracSystem.Readings
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ChartMean
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Charts
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.SmoothSection
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Push

/-!
# Readings of smooth sections over closed orbifolds

The smooth sections of a metric bundle over a closed orbifold have readings in finitely many charts
of the manifold over the orbifold, as in `DiracSystem.Readings`.  So operators of Dirac type can be
treated as over a closed manifold.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.readings`: the readings.
-/

open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold Module MeasureTheory Filter

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- On compact sets in a chart the volume is at most a multiple of that of the vector space. -/
theorem InstantonKnot.MetricFrame.exists_restrict_le [MeasurableSpace E] [BorelSpace E]
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
    (T : InstantonKnot.MetricFrame I M n) (c : M) {K : Set M} (hK : IsCompact K)
    (hKc : K ⊆ (extChartAt I c).source) : ∃ C : ℝ≥0, T.volume.restrict K ≤
      (C : ℝ≥0∞) • ((finBasis ℝ E).addHaar.restrict (extChartAt I c '' K)).map
        (extChartAt I c).symm := by
  set φ := extChartAt I c with hφ
  have hφK : φ '' K ⊆ φ.target := image_subset_iff.2 fun x hx => φ.map_source (hKc hx)
  have hφKc : IsCompact (φ '' K) := hK.image_of_continuousOn ((continuousOn_extChartAt c).mono hKc)
  obtain ⟨B, hB⟩ := hφKc.exists_bound_of_continuousOn
    ((T.contDiffOn_toReal_chartDensity c).continuousOn.mono hφK)
  refine ⟨B.toNNReal, Measure.le_iff.2 fun s hs => ?_⟩
  have hsK : MeasurableSet (s ∩ K) := hs.inter hK.measurableSet
  have h1 : φ.target ∩ φ.symm ⁻¹' (s ∩ K) = φ.symm ⁻¹' s ∩ φ '' K := by
    ext y
    refine ⟨fun hy => ⟨hy.2.1, φ.symm y, hy.2.2, φ.right_inv hy.1⟩, ?_⟩
    rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, φ.left_inv (hKc hx)] at hy
    exact ⟨φ.map_source (hKc hx), by rw [mem_preimage, φ.left_inv (hKc hx)]; exact ⟨hy, hx⟩⟩
  rw [Measure.restrict_apply hs, frameVolume_apply_of_subset T.frame c hsK
    (inter_subset_right.trans (hKc.trans (extChartAt_source I c).subset)),
    chartVolume_apply T.frame c hsK, ← hφ, h1, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply_of_aemeasurable (((continuousOn_extChartAt_symm c).mono hφK).aemeasurable
      hφKc.measurableSet) hs, Measure.restrict_apply' hφKc.measurableSet, ← setLIntegral_const]
  refine setLIntegral_mono' ?_ fun y hy => ?_
  · rw [← h1]
    exact measurableSet_extChartAt_target_inter_preimage c hsK
  · rw [← ENNReal.ofReal_toReal (T.chartDensity_ne_top c (hφK hy.2))]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB y hy.2))

namespace Orbifold

open OrbifoldSpace

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace MetricBundle

variable (F : MetricBundle T V)

/-- The section of the manifold over the orbifold which has a given reading in a window. -/
def ofChart (c : X) (ψ : E → V) (u : Cover I X) : V :=
  open Classical in
  if u ∈ T.window c then (F.cover.turn (T.cover.index (lift c)) u).symm (ψ (chart I c u)) else 0

variable {F} {c : X} {ψ : E → V}

theorem read_ofChart {u : Cover I X} (hu : u ∈ T.window c) :
    F.cover.read (T.cover.index (lift c)) (F.ofChart c ψ) u = ψ (chart I c u) := by
  rw [InstantonKnot.MetricBundle.read, ofChart, if_pos hu, LinearIsometryEquiv.apply_symm_apply]

theorem tsupport_ofChart_subset (hs : HasCompactSupport ψ) (hψ : tsupport ψ ⊆ T.windowImage c) :
    tsupport (F.ofChart c ψ) ⊆ (chart I c).symm '' tsupport ψ := by
  refine closure_minimal (fun u hu => ?_) (hs.isCompact.image_of_continuousOn
    ((continuousOn_extChartAt_symm _).mono (hψ.trans inter_subset_left))).isClosed
  by_cases h : u ∈ T.window c
  · refine ⟨chart I c u, subset_tsupport ψ fun h0 => hu ?_,
      (chart I c).left_inv (T.window_subset_source c h)⟩
    rw [ofChart, if_pos h, h0, map_zero]
  · exact (hu (if_neg h)).elim

variable [FiniteDimensional ℝ V]

theorem isSmooth_ofChart (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hψc : tsupport ψ ⊆ T.windowImage c) : F.cover.IsSmooth (F.ofChart c ψ) := by
  refine InstantonKnot.MetricBundle.isSmooth_iff.2 fun u => ?_
  by_cases hu : u ∈ T.window c
  · refine (InstantonKnot.MetricBundle.isSmoothAt_iff (T.window_subset_gauge c hu)).2 ?_
    refine (hψ.contMDiff.contMDiffAt.comp u (contMDiffAt_extChartAt'
      ((extChartAt_source I _).subset (T.window_subset_source c hu)))).congr_of_eventuallyEq ?_
    filter_upwards [(T.isUniformized_window c).isOpen.mem_nhds hu] with z hz using read_ofChart hz
  · refine (InstantonKnot.MetricBundle.isSmooth_zero.isSmoothAt u).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 fun h => hu ?_)
    obtain ⟨y, hy, rfl⟩ := tsupport_ofChart_subset hs hψc h
    exact (hψc hy).2

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [CompactSpace X] (F)

/-- The reading of a smooth section in the chart at `c`. -/
private def readChart (c : X) : SmoothSection F →ₗ[ℝ] (E → V) where
  toFun u := F.cover.read (T.cover.index (lift c)) (u ∘ proj) ∘ (chart I c).symm
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

private theorem contDiffOn_readChart (c : X) (u : SmoothSection F) :
    ContDiffOn ℝ ∞ (F.readChart c u) (T.windowImage c) :=
  ((u.isSmooth _).comp ((contMDiffOn_extChartAt_symm _).mono inter_subset_left)
    fun _ hy => T.window_subset_gauge c hy.2).contDiffOn

private theorem setIntegral_le (c : X) {K : Set E} (hK : IsCompact K) (hKc : K ⊆ T.windowImage c) :
    ∃ C : ℝ, ∀ u : SmoothSection F,
      ∫ y in K, ‖F.readChart c u y‖ ^ 2 ∂(finBasis ℝ E).addHaar ≤ C * ‖u‖ ^ 2 := by
  borelize X
  set μ := (finBasis ℝ E).addHaar
  have h1 : ContinuousOn (chart I c).symm K :=
    (continuousOn_extChartAt_symm _).mono (hKc.trans inter_subset_left)
  obtain ⟨D, hD⟩ := T.cover.exists_map_extChartAt_symm_le (lift c) hK
    (hKc.trans inter_subset_left) μ
  obtain ⟨B, -, hB⟩ := T.exists_map_restrict_le (hK.image_of_continuousOn h1)
  have h2 : AEMeasurable (proj ∘ (chart I c).symm) (μ.restrict K) :=
    (continuous_proj.comp_continuousOn h1).aemeasurable hK.measurableSet
  have h3 : (μ.restrict K).map (chart I c).symm ≤
      (D : ℝ≥0∞) • T.cover.volume.restrict ((chart I c).symm '' K) := by
    have h5 : ∀ᵐ v ∂(μ.restrict K).map (chart I c).symm, v ∈ (chart I c).symm '' K := by
      refine (ae_map_iff (h1.aemeasurable hK.measurableSet)
        (hK.image_of_continuousOn h1).measurableSet).2 ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with y hy using mem_image_of_mem _ hy
    rw [← Measure.restrict_eq_self_of_ae_mem h5, ← Measure.restrict_smul]
    exact Measure.restrict_mono_measure hD _
  have h3 : (μ.restrict K).map (proj ∘ (chart I c).symm) ≤ ((D * B : ℝ≥0) : ℝ≥0∞) • T.volume := by
    rw [← AEMeasurable.map_map_of_aemeasurable continuous_proj.measurable.aemeasurable
      (h1.aemeasurable hK.measurableSet), ENNReal.coe_mul, mul_smul]
    refine (Measure.map_mono h3 continuous_proj.measurable).trans ?_
    rw [Measure.map_smul]
    gcongr
    exact hB.trans (by gcongr; exact Measure.restrict_le_self)
  refine ⟨(D * B : ℝ≥0), fun u => ?_⟩
  have h4 : Continuous fun x => ‖u x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using (u.isSmooth.contMDiff_inner u.isSmooth).continuous
  calc ∫ y in K, ‖F.readChart c u y‖ ^ 2 ∂μ =
        ∫ x, ‖u x‖ ^ 2 ∂(μ.restrict K).map (proj ∘ (chart I c).symm) := by
        rw [integral_map h2 h4.aestronglyMeasurable]
        refine integral_congr_ae (.of_forall fun y => ?_)
        exact congrArg (· ^ 2) (LinearIsometryEquiv.norm_map _ _)
    _ ≤ ∫ x, ‖u x‖ ^ 2 ∂((D * B : ℝ≥0) : ℝ≥0∞) • T.volume :=
        integral_mono_measure h3 (.of_forall fun _ => sq_nonneg _)
          ((h4.integrable_of_hasCompactSupport (.of_compactSpace _)).smul_measure
            ENNReal.coe_ne_top)
    _ = _ := by
        rw [integral_smul_measure, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
        simp

private theorem eLpNorm_two_eq {α Z : Type*} [MeasurableSpace α] [NormedAddCommGroup Z]
    {ν : Measure α} {q : α → Z} (hq : MemLp q 2 ν) :
    eLpNorm q 2 ν = ENNReal.ofReal √(∫ x, ‖q x‖ ^ 2 ∂ν) := by
  rw [hq.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp

variable [T2Space X]

/-- A sum over the fibres in a window is bounded by the summand in the chart. -/
private theorem exists_norm_le_of_sum (F : MetricBundle T V) (c : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : SmoothSection F) (s : Cover I X → V) (q : E → V),
      AEStronglyMeasurable s T.cover.volume → ContinuousOn q (T.coreImage c) →
      (∀ u ∈ T.window c, u ∈ regular → t (proj u) = ∑ m ∈ T.windowMoves c, s (move m u)) →
      (∀ x ∉ proj '' T.window c, t x = 0) → (∀ u ∈ T.window c, u ∉ T.windowCore c → s u = 0) →
      (∀ y ∈ T.coreImage c, ‖s ((chart I c).symm y)‖ ≤ ‖q y‖) →
      ‖t‖ ≤ C * √(∫ y in T.coreImage c, ‖q y‖ ^ 2 ∂(finBasis ℝ E).addHaar) := by
  borelize X
  set μ := (finBasis ℝ E).addHaar
  have hW := T.isUniformized_window c
  have hK := T.isCompact_coreImage c
  obtain ⟨B, hB⟩ := T.cover.exists_restrict_le (lift c) (T.isCompact_windowCore c)
    (inter_subset_left.trans (T.window_subset_source c))
  obtain ⟨D, hD⟩ := T.cover.exists_map_extChartAt_symm_le (lift c) hK
    ((T.coreImage_subset c).trans inter_subset_left) μ
  refine ⟨(T.windowMoves c).card * √B, by positivity, fun t s q hs hq h h0 hs0 hsq => ?_⟩
  have h1 : AEMeasurable (chart I c).symm (μ.restrict (T.coreImage c)) :=
    ((continuousOn_extChartAt_symm _).mono ((T.coreImage_subset c).trans
      inter_subset_left)).aemeasurable hK.measurableSet
  have h2 : AEStronglyMeasurable s ((μ.restrict (T.coreImage c)).map (chart I c).symm) :=
    hs.mono_ac ((Measure.absolutelyContinuous_of_le hD).trans
      (Measure.smul_absolutelyContinuous (c := D)))
  have h3 : ‖t‖ₑ ≤ (T.windowMoves c).card * (ENNReal.ofReal √B *
      eLpNorm q 2 (μ.restrict (T.coreImage c))) := by
    rw [← SmoothSection.eLpNorm_eq]
    refine (MetricFrame.eLpNorm_le_of_sum hW (t.isSmooth.memLp 2 (.of_compactSpace _)).1
      hs.restrict one_le_two ?_ h0).trans (mul_le_mul_right ?_ _)
    · filter_upwards [ae_restrict_mem hW.isOpen.measurableSet,
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular)]
        with u hu hu' using h u hu (not_not.1 hu')
    · calc eLpNorm s 2 (T.cover.volume.restrict (T.window c)) =
          eLpNorm s 2 (T.cover.volume.restrict (T.windowCore c)) := by
            rw [← eLpNorm_indicator_eq_eLpNorm_restrict hW.isOpen.measurableSet,
              ← eLpNorm_indicator_eq_eLpNorm_restrict (T.isCompact_windowCore c).measurableSet]
            refine congrArg (eLpNorm · 2 _) (funext fun u => ?_)
            by_cases hu : u ∈ T.windowCore c
            · rw [indicator_of_mem hu, indicator_of_mem hu.1]
            · rw [indicator_of_notMem hu]
              exact indicator_apply_eq_zero.2 fun hu' => hs0 u hu' hu
        _ ≤ eLpNorm s 2 ((B : ℝ≥0∞) • (μ.restrict (T.coreImage c)).map (chart I c).symm) :=
          eLpNorm_mono_measure _ hB
        _ = ENNReal.ofReal √B * eLpNorm (s ∘ (chart I c).symm) 2 (μ.restrict (T.coreImage c)) := by
          rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top, eLpNorm_map_measure h2 h1,
            Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg B.coe_nonneg (by norm_num),
            ENNReal.ofReal_coe_nnreal, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one,
            ENNReal.toReal_ofNat]
        _ ≤ _ := by
          refine mul_le_mul_right (eLpNorm_mono_ae ?_) _
          filter_upwards [ae_restrict_mem hK.measurableSet] with y hy using hsq y hy
  have h4 : MemLp q 2 (μ.restrict (T.coreImage c)) :=
    (memLp_two_iff_integrable_sq_norm (hq.aestronglyMeasurable hK.measurableSet)).2
      ((hq.norm.pow 2).integrableOn_compact hK)
  rw [eLpNorm_two_eq h4, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ofReal_norm, ← mul_assoc] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

/-- A smooth section times a function of the partition of unity. -/
private def part (c : X) (u : SmoothSection F) : SmoothSection F :=
  .mk F (fun x => T.weight c x • u x) (u.isSmooth.smul (T.isSmoothFunction_weight c))

private theorem sum_part (u : SmoothSection F) : ∑ c : T.chartIndex, F.part c u = u := by
  refine DFunLike.ext _ _ fun x => ?_
  have h := map_sum (AddMonoidHom.mk' (fun u : SmoothSection F => u x) fun _ _ => rfl)
    (fun c : T.chartIndex => F.part c u) Finset.univ
  refine h.trans ?_
  change ∑ c : T.chartIndex, T.weight c x • u x = u x
  rw [← Finset.sum_smul, Finset.sum_coe_sort T.chartIndex fun c => T.weight c x, T.sum_weight,
    one_smul]

/-- A part of a smooth section is close to the sum over the fibres of a section with a reading
close to its own. -/
private theorem exists_norm_sub_le (c : X) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : E → V) (s : Cover I X → V) (G : SmoothSection F),
      AEStronglyMeasurable s T.cover.volume → ContinuousOn w (T.coreImage c) →
      (∀ v ∈ T.window c, v ∈ regular → G (proj v) = ∑ m ∈ T.windowMoves c, s (move m v)) →
      (∀ x ∉ proj '' T.window c, G x = 0) →
      (∀ v ∈ T.window c, v ∉ T.windowCore c → s v = 0) →
      (∀ v ∈ T.windowCore c, F.cover.read (T.cover.index (lift c)) s v =
        T.weight c (proj v) • w (chart I c v)) → ∀ u : SmoothSection F,
      ‖F.part c u - ((T.windowMoves c).card : ℝ)⁻¹ • G‖ ≤
        C * √(∫ y in T.coreImage c, ‖F.readChart c u y - w y‖ ^ 2 ∂(finBasis ℝ E).addHaar) := by
  borelize X
  obtain ⟨C, hC, h⟩ := F.exists_norm_le_of_sum c
  refine ⟨C, hC, fun w s G hs hw hG hG0 hs0 hsw u => ?_⟩
  have hW := T.isUniformized_window c
  set N := ((T.windowMoves c).card : ℝ) with hN
  have hN0 : N ≠ 0 := by
    obtain ⟨m, hm, -⟩ := hW.surjOn (T.lift_mem_window c) ⟨T.lift_mem_window c, rfl⟩
    exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm)
  have hN1 : |N⁻¹| ≤ 1 := by
    have : 1 ≤ N :=
      Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 fun h => hN0 (by simp [hN, h]))
    rw [abs_inv, abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ this
  have h0 (x : X) (hx : x ∉ tsupport (T.weight c)) : F.part c u x = 0 := by
    change T.weight c x • u x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  refine h _ (fun v => N⁻¹ • (F.part c u (proj v) - s v)) _ ?_ ?_ (fun v hv hv' => ?_)
    (fun x hx => ?_) (fun v hv hv' => ?_) ?_
  · exact (((F.part c u).isSmooth.memLp 2 (.of_compactSpace _)).1.comp_quasiMeasurePreserving
      T.quasiMeasurePreserving_proj |>.sub hs).const_smul _
  · exact ((F.contDiffOn_readChart c u).continuousOn.mono (T.coreImage_subset c)).sub hw
  · have h1 (m : Move I X) (hm : m ∈ T.windowMoves c) : proj (move m v) = proj v :=
      proj_move m (hW.subset_source hm hv)
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← hG v hv hv',
      Finset.sum_congr rfl fun m hm => by rw [h1 m hm], Finset.sum_const, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hN0]
    rfl
  · rw [SmoothSection.coe_sub, Pi.sub_apply, h0 x fun h => hx (T.tsupport_weight_subset c h),
      SmoothSection.coe_smul, Pi.smul_apply, hG0 x hx, smul_zero, sub_zero]
  · rw [h0 _ fun h => hv' ⟨hv, h⟩, hs0 v hv hv', sub_zero, smul_zero]
  · rintro _ ⟨v, hv, rfl⟩
    have h1 := (chart I c).left_inv (T.window_subset_source c hv.1)
    have h2 : F.cover.turn (T.cover.index (lift c)) v (F.part c u (proj v) - s v) =
        T.weight c (proj v) • (F.readChart c u (chart I c v) - w (chart I c v)) := by
      rw [map_sub, smul_sub, ← hsw v hv]
      congr 1
      refine (map_smul _ _ _).trans ?_
      change _ = _ • F.cover.turn _ _ (u (proj _))
      rw [h1]
    rw [h1, norm_smul, Real.norm_eq_abs, ← (F.cover.turn (T.cover.index (lift c)) v).norm_map, h2,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (T.weight_nonneg c _)]
    exact (mul_le_of_le_one_left (mul_nonneg (T.weight_nonneg c _) (norm_nonneg _)) hN1).trans
      (mul_le_of_le_one_left (norm_nonneg _) (T.weight_le_one c _))

private theorem norm_sq_le : ∃ C : ℝ, ∀ u : SmoothSection F, ‖u‖ ^ 2 ≤
    C * ∑ c : T.chartIndex, ∫ y in T.coreImage c, ‖F.readChart c u y‖ ^ 2
      ∂(finBasis ℝ E).addHaar := by
  choose C hC h using fun c : T.chartIndex => F.exists_norm_sub_le c
  refine ⟨∑ c, C c ^ 2, fun u => ?_⟩
  have h1 (c : T.chartIndex) := h c 0 0 0 aestronglyMeasurable_zero continuousOn_const
    (fun _ _ _ => by simp) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun v _ => by
      rw [Pi.zero_apply, smul_zero]
      exact map_zero _) u
  simp only [smul_zero, sub_zero, Pi.zero_apply] at h1
  calc ‖u‖ ^ 2 = ‖∑ c : T.chartIndex, F.part c u‖ ^ 2 := by rw [F.sum_part]
    _ ≤ (∑ c : T.chartIndex, C c * √(∫ y in T.coreImage c, ‖F.readChart c u y‖ ^ 2
          ∂(finBasis ℝ E).addHaar)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun c _ => h1 c) 2
    _ ≤ _ := (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq (by
      congr 1
      exact Finset.sum_congr rfl fun c _ => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _))

omit [MeasurableSpace E] [BorelSpace E] [CompactSpace X] in
/-- The sum over the fibres of a section with a given reading. -/
private theorem exists_sum_ofChart (c : X) {ψ : E → V} (hψ : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) (hψc : tsupport ψ ⊆ T.windowImage c) :
    F.cover.IsSmooth (F.ofChart c ψ) ∧ HasCompactSupport (F.ofChart c ψ) ∧
      ∃ G : SmoothSection F, (∀ v ∈ T.window c, v ∈ regular →
        G (proj v) = ∑ m ∈ T.windowMoves c, F.ofChart c ψ (move m v)) ∧
          ∀ x ∉ proj '' T.window c, G x = 0 := by
  have h1 : F.cover.IsSmooth (F.ofChart c ψ) := isSmooth_ofChart hψ hs hψc
  have h2 := tsupport_ofChart_subset (F := F) hs hψc
  have h3 : HasCompactSupport (F.ofChart c ψ) := (hs.isCompact.image_of_continuousOn
    ((continuousOn_extChartAt_symm _).mono (hψc.trans inter_subset_left))).of_isClosed_subset
      (isClosed_tsupport _) h2
  have h4 : tsupport (F.ofChart c ψ) ⊆ T.window c := by
    refine h2.trans ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hψc hy).2
  obtain ⟨f, hf, hf0, hfW⟩ := F.exists_push (T.isUniformized_window c) h1 h3 h4
  exact ⟨h1, h3, .mk F f hf, fun v hv hv' => (hfW v hv hv').1, fun x hx =>
    Function.notMem_support.1 fun h => hx (image_mono ((subset_tsupport _).trans h4) (hf0 h))⟩

private theorem exists_inner_eq (c : X) {ψ : E → V} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hψc : tsupport ψ ⊆ T.windowImage c) : ∃ q : SmoothSection F, ∀ u : SmoothSection F,
      ⟪u, q⟫ = ∫ y, (chartDensity T.cover.frame (lift c) y).toReal * ⟪F.readChart c u y, ψ y⟫
        ∂(finBasis ℝ E).addHaar := by
  borelize X
  have hW := T.isUniformized_window c
  obtain ⟨h1, h3, q, hq, hq0⟩ := F.exists_sum_ofChart c hψ hs hψc
  have h5 (v : Cover I X) (hv : v ∉ T.window c) : F.ofChart c ψ v = 0 := if_neg hv
  refine ⟨q, fun u => ?_⟩
  set s : Cover I X → ℝ := fun v => ⟪u (proj v), F.ofChart c ψ v⟫
  have h0 {v : Cover I X} (hv : F.ofChart c ψ v = 0) : s v = 0 := by
    change ⟪_, _⟫ = _
    rw [hv, inner_zero_right]
  have h6 : Continuous s :=
    (InstantonKnot.MetricBundle.IsSmooth.contMDiff_inner u.isSmooth h1).continuous
  have h7 : Integrable s T.cover.volume := h6.integrable_of_hasCompactSupport
    (h3.mono fun v hv hv' => hv (h0 hv'))
  rw [SmoothSection.inner_def, MetricFrame.integral_eq_of_sum hW (s := s)
    (u.isSmooth.contMDiff_inner q.isSmooth).continuous.aestronglyMeasurable h7 ?_
      (fun x hx => by rw [hq0 x hx, inner_zero_right]) fun v hv => h0 (h5 v hv)]
  · have h8 (v : Cover I X) (hv : v ∉ (chartAt H (lift c : Cover I X)).source) : s v = 0 :=
      h0 (h5 v fun h => hv ((extChartAt_source I _).subset (T.window_subset_source c h)))
    have h9 (y : E) (hy : y ∉ T.windowImage c) : ψ y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hy (hψc h)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h8, InstantonKnot.MetricFrame.volume,
      frameVolume_restrict_chartAt_source, T.cover.integral_chartVolume _ h6.aestronglyMeasurable]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (chart I c).target) fun y hy => ?_)
    swap
    · rw [h9 y fun h => hy h.1, inner_zero_right, mul_zero]
    refine setIntegral_congr_fun (measurableSet_extChartAt_target I _) fun y hy => ?_
    refine congrArg ((chartDensity T.cover.frame (lift c) y).toReal * ·) ?_
    by_cases h : (chart I c).symm y ∈ T.window c
    · have h10 := read_ofChart (F := F) (ψ := ψ) h
      rw [(chart I c).right_inv hy] at h10
      rw [← h10]
      exact (LinearIsometryEquiv.inner_map_map _ _ _).symm
    · rw [h0 (h5 _ h), h9 y fun h' => h h'.2, inner_zero_right]
  · filter_upwards [ae_restrict_mem hW.isOpen.measurableSet,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular)]
      with v hv hv'
    rw [hq v hv (not_not.1 hv'), inner_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    change _ = ⟪_, _⟫
    rw [proj_move m (hW.subset_source hm hv)]

private theorem exists_tendsto_of_local {u : ℕ → SmoothSection F}
    (h : ∀ c : T.chartIndex, ∃ (W : Set E) (w : E → V), IsOpen W ∧ T.coreImage c ⊆ W ∧
      W ⊆ T.windowImage c ∧ ContDiffOn ℝ ∞ w W ∧
        (∀ n, IntegrableOn (fun y => ‖F.readChart c (u n) y - w y‖ ^ 2) W (finBasis ℝ E).addHaar) ∧
        Tendsto (fun n => ∫ y in W, ‖F.readChart c (u n) y - w y‖ ^ 2 ∂(finBasis ℝ E).addHaar)
          atTop (𝓝 0)) : ∃ a, Tendsto u atTop (𝓝 a) := by
  choose W w hW hcW hWc hw hi hlim using h
  have h1 (c : T.chartIndex) : ∃ G : SmoothSection F, ∃ C : ℝ, ∀ n,
      ‖F.part c (u n) - G‖ ≤ C * √(∫ y in W c, ‖F.readChart c (u n) y - w c y‖ ^ 2
        ∂(finBasis ℝ E).addHaar) := by
    obtain ⟨C, hC, h⟩ := F.exists_norm_sub_le c
    obtain ⟨χ, hχ, hχc, hχW, -, U, hU, hcU, hχ1⟩ :=
      DiracSystem.exists_cutoff (T.isCompact_coreImage c) (hW c) (hcW c)
    set ψ : E → V := fun y => χ y • (T.weight c (proj ((chart I (c : X)).symm y)) • w c y)
    have h1 : ContDiffOn ℝ ∞ (fun y => T.weight c (proj ((chart I (c : X)).symm y))) (W c) :=
      ((T.isSmoothFunction_weight c).comp_contMDiffOn
        ((contMDiffOn_extChartAt_symm _).mono ((hWc c).trans inter_subset_left))).contDiffOn
    have h2 : tsupport ψ ⊆ tsupport χ := tsupport_smul_subset_left _ _
    obtain ⟨h3, h5, G, hG, hG0⟩ := F.exists_sum_ofChart c (ψ := ψ)
      (DiracSystem.contDiff_smul_of_contDiffOn (hW c) hχ hχW (h1.smul (hw c)))
      (hχc.of_isClosed_subset (isClosed_tsupport _) h2) (h2.trans (hχW.trans (hWc c)))
    have h4 (v : Cover I X) (hv : v ∈ T.window c) :
        F.cover.read (T.cover.index (lift (c : X))) (F.ofChart c ψ) v =
          χ (chart I (c : X) v) • T.weight c (proj v) • w c (chart I (c : X) v) := by
      rw [read_ofChart hv]
      change _ • T.weight c (proj _) • _ = _
      rw [(chart I (c : X)).left_inv (T.window_subset_source c hv)]
    refine ⟨_, C, fun n => (h (w c) _ G (h3.memLp (p := 2) h5).1
      ((hw c).continuousOn.mono (hcW c)) hG hG0 (fun v hv hv' => ?_) (fun v hv => ?_)
      (u n)).trans ?_⟩
    · refine (F.cover.turn (T.cover.index (lift (c : X))) v).map_eq_zero_iff.1 ((h4 v hv).trans ?_)
      rw [image_eq_zero_of_notMem_tsupport fun h => hv' ⟨hv, h⟩, zero_smul, smul_zero]
    · rw [h4 v hv.1, hχ1 _ (hcU (mem_image_of_mem _ hv)), one_smul]
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (setIntegral_mono_set (hi c n)
        (.of_forall fun _ => sq_nonneg _) (hcW c).eventuallyLE)) hC
  choose G C h2 using h1
  refine ⟨∑ c, G c, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) (g := fun n => ∑ c, C c * √(∫ y in W c, ‖F.readChart c (u n) y - w c y‖ ^ 2
        ∂(finBasis ℝ E).addHaar)) ?_)⟩
  · rw [← F.sum_part (u n), ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_le _ fun c _ => ?_
    rw [F.sum_part]
    exact h2 c n
  · have h3 (c : T.chartIndex) := ((hlim c).sqrt).const_mul (C c)
    simpa using tendsto_finsetSum Finset.univ fun c _ => h3 c

/-- **The readings of the smooth sections** over a closed orbifold in finitely many charts. -/
def readings : DiracSystem.Readings V (SmoothSection F) T.chartIndex (finBasis ℝ E).addHaar where
  domain c := T.windowImage c
  isOpen_domain c := T.isOpen_windowImage c
  core c := T.coreImage c
  isCompact_core c := T.isCompact_coreImage c
  core_subset c := T.coreImage_subset c
  density c y := (chartDensity T.cover.frame (lift (c : X)) y).toReal
  contDiffOn_density _ := (T.cover.contDiffOn_toReal_chartDensity _).mono inter_subset_left
  density_pos _ _ hy := T.cover.toReal_chartDensity_pos _ hy.1
  read c := F.readChart c
  contDiffOn_read c := F.contDiffOn_readChart c
  norm_sq_le := F.norm_sq_le
  setIntegral_le _ _ := F.setIntegral_le _
  exists_inner_eq _ _ := F.exists_inner_eq _
  exists_tendsto_of_local _ _ h := F.exists_tendsto_of_local h

theorem readings_read (c : T.chartIndex) (u : SmoothSection F) (y : E) :
    F.readings.read c u y = F.cover.turn (T.cover.index (lift (c : X))) ((chart I (c : X)).symm y)
      (u (proj ((chart I (c : X)).symm y))) := rfl

end MetricBundle

end Orbifold

end FurtherProofs
