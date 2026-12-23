/-
Integrals of the components of sections over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CompactVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Components
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize

/-!
# Integrals of components

A section over an orbifold may be given by its components in a chart.  On compact sets the norms of
the components, with their derivatives up to a given order, and those of the section bound each
other.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_lintegral_components_le`,
  `FurtherProofs.Orbifold.MetricBundle.exists_lintegral_orderSize_le`: the two bounds.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter MeasureTheory Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*}
  [I.Boundaryless] [FiniteDimensional ℝ V] {F : MetricBundle T V} {s : ι → X → V}
  {c : E → X} {a : ι → E → G} {z : E} [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] [MeasurableSpace X] [BorelSpace X] {K : Set E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A smooth map to a neighbourhood of a point which is the identity near this point. -/
private theorem exists_contDiff_mem {O : Set E} (hO : O ∈ 𝓝 z) :
    ∃ f : E → E, ContDiff ℝ ∞ f ∧ (∀ y, f y ∈ O) ∧ ∀ᶠ y in 𝓝 z, f y = y := by
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  let χ : ContDiffBump z := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => z + χ y • (y - z), contDiff_const.add (χ.contDiff.smul (contDiff_id.sub
    contDiff_const)), fun y => hrO ?_, ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hy : dist y z < r / 2
    · rw [dist_eq_norm] at hy
      nlinarith [χ.le_one (x := y), χ.nonneg (x := y), norm_nonneg (y - z)]
    · rw [χ.zero_of_le_dist (not_lt.1 hy), zero_mul]
      exact hr
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hy]

variable (T μ) in
/-- Near a point a diffeomorphism to the manifold over the orbifold carries the measure to a
measure which is comparable with the volume of the orbifold. -/
private theorem exists_map_le (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E (Cover I X) ∞)
    (hz : z ∈ Φ.source) {O : Set E} (hO : O ∈ 𝓝 z) :
    ∃ (g : E → X) (L : Set E) (C : ℝ≥0), Continuous g ∧ IsCompact L ∧ L ∈ 𝓝 z ∧ L ⊆ O ∧
      (∀ y ∈ L, g y = proj (Φ y)) ∧ (μ.restrict L).map g ≤ (C : ℝ≥0∞) • T.volume ∧
      T.volume.restrict (g '' interior L) ≤ (C : ℝ≥0∞) • (μ.restrict L).map g := by
  let _ : MeasureSpace E := ⟨μ⟩
  have : (volume : Measure E).IsAddHaarMeasure := ‹μ.IsAddHaarMeasure›
  have hinj {q : E → Cover I X} {y : E} (h : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ q y) :
      Function.Injective (mfderiv 𝓘(ℝ, E) I q y) :=
    (h.mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨f, hf, hfΦ, hf1⟩ := exists_contDiff_mem (Φ.open_source.mem_nhds hz)
  set q : E → Cover I X := Φ ∘ f
  have hq : ContMDiff 𝓘(ℝ, E) I ∞ q := Φ.contMDiffOn_toFun.comp_contMDiff hf.contMDiff hfΦ
  have hqΦ : q =ᶠ[𝓝 z] Φ := hf1.mono fun y hy => congrArg Φ hy
  obtain ⟨b, hb, hbO⟩ := InstantonKnot.exists_box T.cover hq rfl (p := z) (by
    rw [hqΦ.mfderiv_eq]
    exact hinj ⟨Φ, hz, fun _ _ => rfl⟩) (inter_mem hO hqΦ)
  obtain ⟨L, hL, hzL, hLb⟩ := exists_compact_subset b.map.open_source hb
  have hqL : IsCompact (q '' L) := hL.image hq.continuous
  obtain ⟨C₁, -, h1⟩ := InstantonKnot.exists_map_restrict_le T.cover hq rfl hL fun y hy =>
    hinj ⟨b.map, hLb hy, fun _ h => (b.eqOn h).symm⟩
  obtain ⟨C₂, -, h2⟩ := T.exists_map_restrict_le hqL
  obtain ⟨C₃, -, h3⟩ := b.exists_restrict_image_le hq.continuous hL hLb
  have hO' : IsOpen (q '' interior L) := by
    rw [← (b.eqOn.mono (interior_subset.trans hLb)).image_eq]
    exact b.map.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans hLb)
  have h4 : (μ.restrict L).map q ≤ (C₁ : ℝ≥0∞) • T.cover.volume.restrict (q '' L) := by
    rw [← Measure.restrict_smul, ← Measure.restrict_eq_self_of_ae_mem ((ae_map_iff
      hq.continuous.aemeasurable hqL.measurableSet).2 ((ae_restrict_mem hL.measurableSet).mono
        fun y hy => mem_image_of_mem q hy))]
    exact Measure.restrict_mono Subset.rfl h1
  have hg : Continuous (proj ∘ q) := continuous_proj.comp hq.continuous
  have h5 : (μ.restrict L).map (proj ∘ q) = ((μ.restrict L).map q).map proj :=
    (Measure.map_map continuous_proj.measurable hq.continuous.measurable).symm
  refine ⟨proj ∘ q, L, max (C₁ * C₂) C₃, hg, hL, mem_interior_iff_mem_nhds.1 hzL,
    fun y hy => (hbO (hLb hy)).1, fun y hy => congrArg proj (hbO (hLb hy)).2, ?_, ?_⟩
  · rw [h5]
    calc _ ≤ ((C₁ : ℝ≥0∞) • T.cover.volume.restrict (q '' L)).map proj :=
          Measure.map_mono h4 continuous_proj.measurable
      _ = (C₁ : ℝ≥0∞) • (T.cover.volume.restrict (q '' L)).map proj := Measure.map_smul ..
      _ ≤ (C₁ : ℝ≥0∞) • (C₂ : ℝ≥0∞) • T.volume.restrict (proj '' (q '' L)) := by gcongr
      _ ≤ (C₁ : ℝ≥0∞) • (C₂ : ℝ≥0∞) • T.volume := by
          gcongr
          exact Measure.restrict_le_self
      _ ≤ _ := by
          rw [smul_smul]
          gcongr
          exact_mod_cast le_max_left _ _
  · rw [h5, image_comp]
    calc _ ≤ (T.cover.volume.restrict (q '' interior L)).map proj := T.restrict_image_le hO'
      _ ≤ (T.cover.volume.restrict (q '' L)).map proj := Measure.map_mono
          (Measure.restrict_mono (image_mono interior_subset) le_rfl) continuous_proj.measurable
      _ ≤ ((C₃ : ℝ≥0∞) • (μ.restrict L).map q).map proj :=
          Measure.map_mono h3 continuous_proj.measurable
      _ = (C₃ : ℝ≥0∞) • ((μ.restrict L).map q).map proj := Measure.map_smul ..
      _ ≤ _ := by
          gcongr
          exact_mod_cast le_max_right _ _

/-- **The norms of the components** over a compact set are bounded by those of the sections. -/
theorem exists_lintegral_components_le (hK : IsCompact K) (h : ∀ z ∈ K, F.IsReadAt s c a z)
    (hs : ∀ u, F.IsSmooth (s u)) (m : ℕ) : ∃ C : ℝ≥0, ∀ u, ∀ B : Set X, MeasurableSet B →
      ∑ l ∈ Finset.range (m + 1), ∫⁻ z in K ∩ c ⁻¹' B, ‖iteratedFDeriv ℝ l (a u) z‖ₑ ^ 2 ∂μ ≤
        C * ∫⁻ x in B, F.orderSize m (s u) x ^ 2 ∂T.volume := by
  refine hK.induction_on (p := fun S => ∃ C : ℝ≥0, ∀ u, ∀ B : Set X, MeasurableSet B →
    ∑ l ∈ Finset.range (m + 1), ∫⁻ z in S ∩ c ⁻¹' B, ‖iteratedFDeriv ℝ l (a u) z‖ₑ ^ 2 ∂μ ≤
      C * ∫⁻ x in B, F.orderSize m (s u) x ^ 2 ∂T.volume) ?_ ?_ ?_ fun z hz => ?_
  · exact ⟨0, by simp⟩
  · rintro S S' hS ⟨C, hC⟩
    exact ⟨C, fun u B hB => le_trans (Finset.sum_le_sum fun l _ =>
      lintegral_mono_set (inter_subset_inter_left _ hS)) (hC u B hB)⟩
  · rintro S S' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun u B hB => ?_⟩
    rw [ENNReal.coe_add, add_mul]
    refine le_trans (Finset.sum_le_sum fun l _ => ?_) ((Finset.sum_add_distrib ..).trans_le
      (add_le_add (hC u B hB) (hC' u B hB)))
    rw [union_inter_distrib_right]
    exact lintegral_union_le _ _ _
  · obtain ⟨C₁, h1⟩ := (h z hz).exists_enorm_iteratedFDeriv_le hs m
    obtain ⟨Φ, k, U, L, L', hU, hzU, hUΦ, -, -, -, hΦ⟩ := (h z hz).exists_isOpen m
    obtain ⟨g, W, C₂, hg, hW, hzW, hWO, hgW, h2, -⟩ := exists_map_le T μ Φ (hUΦ hzU)
      (inter_mem h1 (hU.mem_nhds hzU))
    have hgc {y : E} (hy : y ∈ W) : g y = c y := (hgW y hy).trans (hΦ y (hWO hy).2).1
    refine ⟨W, mem_nhdsWithin_of_mem_nhds hzW, (m + 1 : ℕ) * (C₁ ^ 2 * C₂), fun u B hB => ?_⟩
    have h3 (l : ℕ) (hl : l ∈ Finset.range (m + 1)) :
        ∫⁻ z in W ∩ c ⁻¹' B, ‖iteratedFDeriv ℝ l (a u) z‖ₑ ^ 2 ∂μ ≤
          (C₁ ^ 2 * C₂ : ℝ≥0) * ∫⁻ x in B, F.orderSize m (s u) x ^ 2 ∂T.volume := by
      have hF : Measurable fun x => (C₁ * F.orderSize m (s u) x) ^ 2 :=
        ((measurable_orderSize m (hs u)).const_mul _).pow_const 2
      have h4 : W ∩ c ⁻¹' B = g ⁻¹' B ∩ W := by
        ext y
        rw [inter_comm, mem_inter_iff, mem_inter_iff, mem_preimage, mem_preimage]
        exact and_congr_left fun hy => by rw [hgc hy]
      have h5 : MeasurableSet (g ⁻¹' B ∩ W) := (hg.measurable hB).inter hW.measurableSet
      calc _ ≤ ∫⁻ z in g ⁻¹' B ∩ W, (C₁ * F.orderSize m (s u) (g z)) ^ 2 ∂μ := by
            rw [h4]
            refine setLIntegral_mono' h5 fun y hy => pow_le_pow_left' ?_ 2
            rw [hgc hy.2]
            exact (hWO hy.2).1 u l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
        _ = ∫⁻ x in B, (C₁ * F.orderSize m (s u) x) ^ 2 ∂((μ.restrict W).map g) := by
            rw [setLIntegral_map hB hF hg.measurable, Measure.restrict_restrict (hg.measurable hB)]
        _ ≤ ∫⁻ x in B, (C₁ * F.orderSize m (s u) x) ^ 2 ∂((C₂ : ℝ≥0∞) • T.volume) :=
            lintegral_mono' (Measure.restrict_mono Subset.rfl h2) le_rfl
        _ = _ := by
            rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
            simp only [mul_pow]
            rw [lintegral_const_mul _ ((measurable_orderSize m (hs u)).pow_const 2), ← mul_assoc,
              ENNReal.coe_mul, ENNReal.coe_pow, mul_comm (C₂ : ℝ≥0∞)]
    refine (Finset.sum_le_card_nsmul _ _ _ h3).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    norm_cast

/-- **The norms of the sections** over the image of a compact set are bounded by those of the
components. -/
theorem exists_lintegral_orderSize_le {D : Set E} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (h : ∀ z ∈ D, F.IsReadAt s c a z) (hs : ∀ u, F.IsSmooth (s u)) (m : ℕ) :
    ∃ K' ⊆ D, IsCompact K' ∧ ∃ C : ℝ≥0, ∀ u, ∀ B : Set X, MeasurableSet B →
      ∫⁻ x in c '' K ∩ B, F.orderSize m (s u) x ^ 2 ∂T.volume ≤ C * ∑ l ∈ Finset.range (m + 1),
        ∫⁻ z in K' ∩ c ⁻¹' B, ‖iteratedFDeriv ℝ l (a u) z‖ₑ ^ 2 ∂μ := by
  obtain ⟨K', hK', hKK', hKD'⟩ := exists_compact_between hK hD hKD
  refine ⟨K', hKD', hK', ?_⟩
  refine hK.induction_on (p := fun S => ∃ C : ℝ≥0, ∀ u, ∀ B : Set X, MeasurableSet B →
    ∫⁻ x in c '' S ∩ B, F.orderSize m (s u) x ^ 2 ∂T.volume ≤ C * ∑ l ∈ Finset.range (m + 1),
      ∫⁻ z in K' ∩ c ⁻¹' B, ‖iteratedFDeriv ℝ l (a u) z‖ₑ ^ 2 ∂μ) ?_ ?_ ?_ fun z hz => ?_
  · exact ⟨0, by simp⟩
  · rintro S S' hS ⟨C, hC⟩
    exact ⟨C, fun u B hB => (lintegral_mono_set (inter_subset_inter_left _
      (image_mono hS))).trans (hC u B hB)⟩
  · rintro S S' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun u B hB => ?_⟩
    rw [ENNReal.coe_add, add_mul, image_union, union_inter_distrib_right]
    exact (lintegral_union_le _ _ _).trans (add_le_add (hC u B hB) (hC' u B hB))
  · obtain ⟨C₁, h1⟩ := (h z (hKD hz)).exists_orderSize_le hs m
    obtain ⟨Φ, k, U, L, L', hU, hzU, hUΦ, hk, hL, -, hΦ⟩ := (h z (hKD hz)).exists_isOpen m
    obtain ⟨g, W, C₂, hg, hW, hzW, hWO, hgW, -, h2⟩ := exists_map_le T μ Φ (hUΦ hzU) (inter_mem h1
      (inter_mem (hU.mem_nhds hzU) (mem_interior_iff_mem_nhds.1 (hKK' hz))))
    have hgc {y : E} (hy : y ∈ W) : g y = c y := (hgW y hy).trans (hΦ y (hWO hy).2.1).1
    refine ⟨interior W, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hzW),
      C₂ * (C₁ ^ 2 * (m + 1 : ℕ)), fun u B hB => ?_⟩
    have hF : Measurable fun x => F.orderSize m (s u) x ^ 2 :=
      (measurable_orderSize m (hs u)).pow_const 2
    have ha : ContDiffOn ℝ m (a u) U := (hL.clm_apply ((contMDiffOn_iff_contDiffOn.1 ((hs u k).comp
      (Φ.contMDiffOn_toFun.mono hUΦ) fun y hy => (hk hy).1)).of_le (mod_cast le_top))).congr
        fun y hy => ((hΦ y hy).2 u).1
    have hB' : MeasurableSet (g ⁻¹' B ∩ W) := (hg.measurable hB).inter hW.measurableSet
    have hm (l : ℕ) (hl : l ∈ Finset.range (m + 1)) :
        AEMeasurable (fun y => ‖iteratedFDeriv ℝ l (a u) y‖ₑ ^ 2) (μ.restrict (g ⁻¹' B ∩ W)) := by
      have h3 : ContinuousOn (iteratedFDeriv ℝ l (a u)) U := (ha.continuousOn_iteratedFDerivWithin
        (mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) hU.uniqueDiffOn).congr
          (iteratedFDerivWithin_of_isOpen l hU).symm
      exact ((h3.mono fun y hy => (hWO hy.2).2.1).enorm.aemeasurable hB').pow_const 2
    have h3 : c '' interior W ∩ B = B ∩ g '' interior W := by
      rw [inter_comm, image_congr fun y hy => (hgc (interior_subset hy)).symm]
    have h4 : g ⁻¹' B ∩ W ⊆ K' ∩ c ⁻¹' B := fun y hy => ⟨(hWO hy.2).2.2, by
      rw [mem_preimage, ← hgc hy.2]
      exact hy.1⟩
    calc _ ≤ ∫⁻ x in B, F.orderSize m (s u) x ^ 2 ∂((C₂ : ℝ≥0∞) • (μ.restrict W).map g) := by
          rw [h3, ← Measure.restrict_restrict hB]
          exact lintegral_mono' (Measure.restrict_mono Subset.rfl h2) le_rfl
      _ = C₂ * ∫⁻ y in g ⁻¹' B ∩ W, F.orderSize m (s u) (g y) ^ 2 ∂μ := by
          rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
            setLIntegral_map hB hF hg.measurable, Measure.restrict_restrict (hg.measurable hB)]
      _ ≤ C₂ * ∫⁻ y in g ⁻¹' B ∩ W, (C₁ ^ 2 * (m + 1 : ℕ) : ℝ≥0) *
            ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l (a u) y‖ₑ ^ 2 ∂μ := by
          refine mul_le_mul' le_rfl (setLIntegral_mono' hB' fun y hy => ?_)
          have h5 := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.range (m + 1))
            (fun l => ‖iteratedFDeriv ℝ l (a u) y‖ₑ) one_le_two
          simp only [ENNReal.rpow_two] at h5
          rw [hgc hy.2]
          refine (pow_le_pow_left' ((hWO hy.2).1 u) 2).trans ?_
          rw [mul_pow, ENNReal.coe_mul, mul_assoc, ENNReal.coe_pow]
          refine mul_le_mul' le_rfl (h5.trans_eq ?_)
          norm_num
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_finsetSum' _ hm,
            ENNReal.coe_mul C₂, mul_assoc (C₂ : ℝ≥0∞)]
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum fun l _ =>
            lintegral_mono_set h4))

end FurtherProofs.Orbifold.MetricBundle
