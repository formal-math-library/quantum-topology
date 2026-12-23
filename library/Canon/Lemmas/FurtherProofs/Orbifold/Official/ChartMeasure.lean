/-
Integrals and null sets in the charts of a bifold.
-/
import Canon.Lemmas.TopologicalTheories.Excision.CovariantNorm.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SectionValues

/-!
# Integrals and null sets in the charts of a bifold

Integrals over a compact part of a chart are bounded by those over its image in the bifold.
Continuous quaternions in the charts that are almost everywhere the values of a section are carried
to each other by the changes of frames.

## Main results

* `FurtherProofs.Orbifold.Official.exists_lintegral_comp_chart_le`,
  `FurtherProofs.Orbifold.Official.exists_eLpNorm_comp_chart_le`: integrals in a chart.
* `FurtherProofs.Orbifold.Official.ae_comp_chart`: null sets in a chart.
* `FurtherProofs.Orbifold.Official.turn_eq_of_ae_eq`: changes of frames.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Filter MeasureTheory InstantonWeb GaugeAnalysis FarTopology.Excision.CovariantNorm
open FurtherProofs.InstantonKnot.Official (exists_contDiff_quaternionTurn quaternionTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [LindelofSpace M] [T2Space M] {S : Set M} {A : BifoldAtlas n I M S}

section Integral

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))

/-- An integral over a sheet of a chart, for functions that need not be continuous. -/
theorem lintegral_image_sheet {i : A.Index} {K : Set (Coord n)} (hK : IsSheet A i K)
    {h : Bifold A → ℝ≥0∞} (hh : AEMeasurable h
      ((metricFrame g ho hA).volume.restrict ((fun x => (A.chart i x : Bifold A)) '' K))) :
    ∫⁻ p in (fun x => (A.chart i x : Bifold A)) '' K, h p ∂(metricFrame g ho hA).volume =
      ∫⁻ x in K, chartDensity g i x * h (A.chart i x) := by
  let f : Coord n → Bifold A := A.chart i
  have hm : Measure.map f ((volume.restrict K).withDensity (chartDensity g i)) =
      (metricFrame g ho hA).volume.restrict (f '' K) :=
    map_withDensity_chart (I := I) g ho hA hK.measurableSet hK.isRegularPoint hK.injOn
  have hc : ContinuousOn f K :=
    (A.continuousOn_chart i).mono fun z hz => (hK.isRegularPoint z hz).1
  change AEMeasurable h ((metricFrame g ho hA).volume.restrict (f '' K)) at hh
  change ∫⁻ p in f '' K, h p ∂(metricFrame g ho hA).volume = _
  rw [← hm] at hh ⊢
  rw [lintegral_map' hh ((hc.aemeasurable hK.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    (((continuousOn_chartDensity g i).mono fun z hz => (hK.isRegularPoint z hz).1).aemeasurable
      hK.measurableSet) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _

/-- **Integrals in a chart** over a compact set are bounded by those over its image. -/
theorem exists_lintegral_comp_chart_le {i : A.Index} {K : Set (Coord n)} (hK : IsCompact K)
    (hKd : K ⊆ A.domain i) : ∃ C : ℝ≥0, ∀ h : Bifold A → ℝ≥0∞, AEMeasurable h
      ((metricFrame g ho hA).volume.restrict ((fun x => (A.chart i x : Bifold A)) '' K)) →
      ∫⁻ x in K, h (A.chart i x) ≤ C *
        ∫⁻ p in (fun x => (A.chart i x : Bifold A)) '' K, h p ∂(metricFrame g ho hA).volume := by
  obtain ⟨c, hc, hcK⟩ := hK.exists_forall_le' (f := fun x => √(g.gram i x).det) (a := 0)
    (Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn
      (continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν =>
        (g.contDiffOn_gram i μ ν).continuousOn.mono hKd)))
    fun x hx => Real.sqrt_pos.2 (g.posDef_gram i x (hKd hx)).det_pos
  refine ⟨2 ^ n * Real.toNNReal c⁻¹, fun h hh => ?_⟩
  set J := ∫⁻ p in (fun x => (A.chart i x : Bifold A)) '' K, h p ∂(metricFrame g ho hA).volume
  rw [← sum_orthant (i := i) hK.measurableSet]
  refine (Finset.sum_le_card_nsmul _ _ (Real.toNNReal c⁻¹ * J) fun s _ => ?_).trans_eq
    (by simp [mul_assoc])
  have hs := isSheet_orthant hK.measurableSet hKd s
  have hsK : (fun x => (A.chart i x : Bifold A)) '' (K ∩ {z | IsFree (A.axes i) z} ∩ orthant s) ⊆
      (fun x => (A.chart i x : Bifold A)) '' K :=
    image_mono (inter_subset_left.trans inter_subset_left)
  calc ∫⁻ x in K ∩ {z | IsFree (A.axes i) z} ∩ orthant s, h (A.chart i x)
      ≤ ∫⁻ x in K ∩ {z | IsFree (A.axes i) z} ∩ orthant s,
          Real.toNNReal c⁻¹ * (chartDensity g i x * h (A.chart i x)) := by
        refine setLIntegral_mono' hs.measurableSet fun x hx => ?_
        rw [← mul_assoc]
        refine le_mul_of_one_le_left zero_le ?_
        rw [← ENNReal.ofReal, chartDensity, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.one_le_ofReal, ← div_eq_inv_mul, one_le_div hc]
        exact hcK x hx.1.1
    _ = Real.toNNReal c⁻¹ * ∫⁻ p in (fun x => (A.chart i x : Bifold A)) ''
          (K ∩ {z | IsFree (A.axes i) z} ∩ orthant s), h p ∂(metricFrame g ho hA).volume := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_image_sheet g ho hA hs
          (hh.mono_set hsK)]
    _ ≤ Real.toNNReal c⁻¹ * J := mul_le_mul_right (lintegral_mono_set hsK) _

/-- **Square means in a chart** over a compact set are bounded by those over its image. -/
theorem exists_eLpNorm_comp_chart_le {W : Type*} [NormedAddCommGroup W] {i : A.Index}
    {K : Set (Coord n)} (hK : IsCompact K) (hKd : K ⊆ A.domain i) :
    ∃ C : ℝ≥0, ∀ h : Bifold A → W, AEStronglyMeasurable h
      ((metricFrame g ho hA).volume.restrict ((fun x => (A.chart i x : Bifold A)) '' K)) →
      eLpNorm (fun x => h (A.chart i x)) 2 (volume.restrict K) ≤ C * eLpNorm h 2
        ((metricFrame g ho hA).volume.restrict ((fun x => (A.chart i x : Bifold A)) '' K)) := by
  obtain ⟨C, hC⟩ := exists_lintegral_comp_chart_le g ho hA hK hKd
  refine ⟨C ^ (1 / 2 : ℝ), fun h hh => ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    ENNReal.coe_rpow_of_nonneg _ (by norm_num), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow (hC (fun p => ‖h p‖ₑ ^ (2 : ℝ)) (hh.enorm.pow_const _)) (by norm_num)

/-- What holds almost everywhere in the bifold holds almost everywhere in each chart. -/
theorem ae_comp_chart {s : Bifold A → Prop} (hs : ∀ᵐ p ∂(metricFrame g ho hA).volume, s p)
    (i : A.Index) : ∀ᵐ x ∂volume.restrict (A.domain i), s (A.chart i x) := by
  let f : Coord n → Bifold A := A.chart i
  have hd := (A.isOpen_domain i).measurableSet
  have h1 (t : Finset (Fin n)) : ∀ᵐ x ∂volume.restrict
      (A.domain i ∩ {z | IsFree (A.axes i) z} ∩ orthant t), s (f x) := by
    have hK := isSheet_orthant hd (subset_refl (A.domain i)) t
    have hc : ContinuousOn f (A.domain i ∩ {z | IsFree (A.axes i) z} ∩ orthant t) :=
      (A.continuousOn_chart i).mono fun z hz => (hK.isRegularPoint z hz).1
    have hm : Measure.map f ((volume.restrict (A.domain i ∩ {z | IsFree (A.axes i) z} ∩
        orthant t)).withDensity (chartDensity g i)) = (metricFrame g ho hA).volume.restrict _ :=
      map_withDensity_chart (I := I) g ho hA hK.measurableSet hK.isRegularPoint hK.injOn
    have h2 := ae_of_ae_map ((hc.aemeasurable hK.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ (chartDensity g i))) (hm ▸ ae_restrict_of_ae hs)
    rw [ae_withDensity_iff' (((continuousOn_chartDensity g i).mono fun z hz =>
      (hK.isRegularPoint z hz).1).aemeasurable hK.measurableSet)] at h2
    filter_upwards [h2, ae_restrict_mem hK.measurableSet] with x hx hxK
    exact hx (ENNReal.ofReal_pos.2
      (Real.sqrt_pos.2 (g.posDef_gram i x (hK.isRegularPoint x hxK).1).det_pos)).ne'
  have h2 : (A.domain i ∩ {z | IsFree (A.axes i) z} : Set (Coord n)) =ᵐ[volume] A.domain i :=
    inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 (volume_setOf_not_isFree (A.axes i)))
  have h3 := (ae_restrict_iUnion_iff _ _).2 h1
  rwa [← inter_iUnion, iUnion_orthant, inter_univ, Measure.restrict_congr_set h2] at h3

end Integral

variable {P : BifoldBundle A}

/-- **Continuous quaternions in the charts** that are almost everywhere the values of a section are
carried to each other by the changes of frames. -/
theorem turn_eq_of_ae_eq {q : A.Index → Coord n → ℍ[ℝ]} {f : Bifold A → ℍ[ℝ]}
    (hq : ∀ i, ContinuousOn (q i) (A.domain i))
    (h : ∀ i, q i =ᵐ[volume.restrict (A.domain i)] sectionValue P f i) {i j : A.Index}
    {x y : Coord n} (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y)
    (e : A.chart i x = A.chart j y) : quaternionTurn (P.transition i j x y) (q i x) = q j y := by
  obtain ⟨U, ψ, t, H, hxU, hψ⟩ := exists_isFrameChange_point P hx.1 hy.1 e
  obtain ⟨V, φ, s, K, hyV, hφ⟩ := exists_isFrameChange_point P hy.1 hx.1 e.symm
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
  have hxV : ψ x ∈ V := hψ ▸ hyV
  have h1 : φ ∘ ψ =ᶠ[𝓝 x] id := eventuallyEq_of_isFree (H.trans K).isLift
    (j := i) (V := A.domain i) ⟨A.isOpen_domain i, subset_rfl, mapsTo_id _, contDiffOn_id,
      fun _ _ => rfl⟩ ⟨hxU, hxV⟩ hx.1 hx.2 (by simp [hψ, hφ])
  obtain ⟨W, hWs, hW, hxW⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (H.isLift.1.mem_nhds hxU)
    (((H.contDiffAt hxU).continuousAt).preimage_mem_nhds (K.isLift.1.mem_nhds hxV)))
      (inter_mem h1 ((isOpen_setOf_isFree (A.axes i)).mem_nhds hx.2)))
  have hWU : W ⊆ U := fun r hr => (hWs hr).1.1
  -- the values agree almost everywhere near the point
  have h2 : ∀ᵐ r, r ∈ A.domain i → q i r = sectionValue P f i r :=
    (ae_restrict_iff' (A.isOpen_domain i).measurableSet).1 (h i)
  have h3 : ∀ᵐ r, r ∈ W → q j (ψ r) = sectionValue P f j (ψ r) := by
    have hN := ae_iff.1 ((ae_restrict_iff' (A.isOpen_domain j).measurableSet).1 (h j))
    refine ae_iff.2 (measure_mono_null (fun r hr => ?_)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((K.isLift.2.2.2.1.differentiableOn (by simp)).mono inter_subset_right)
        (measure_mono_null (inter_subset_left (t := V)) hN)))
    simp only [mem_ofPred_eq, Classical.not_imp] at hr
    refine ⟨ψ r, ⟨?_, (hWs hr.1).1.2⟩, (hWs hr.1).2.1⟩
    simp only [mem_ofPred_eq, Classical.not_imp]
    exact ⟨H.isLift.2.2.1 (hWU hr.1), hr.2⟩
  have h4 : (fun r => Λ (t r) (q i r)) =ᵐ[volume.restrict W] fun r => q j (ψ r) := by
    refine (ae_restrict_iff' hW.measurableSet).2 ?_
    filter_upwards [h2, h3] with r h2 h3 hr
    have hf := (hWs hr).2.2
    have hr1 : A.IsRegularPoint i r := ⟨H.isLift.2.1 (hWU hr), hf⟩
    have hr2 : A.IsRegularPoint j (ψ r) :=
      ⟨H.isLift.2.2.1 (hWU hr), (isFree_iff_of_isLift H.isLift (hWU hr)).2 hf⟩
    rw [h2 hr1.1, h3 hr, hΛ' _ (H.isRotation (hWU hr)), H.apply_eq (hWU hr) hf,
      turn_sectionValue hr1 hr2 (H.isLift.2.2.2.2 r (hWU hr)).symm]
  have h5 := Measure.eqOn_open_of_ae_eq h4 hW
    ((hΛ.continuous.comp_continuousOn (H.contDiffOn.continuousOn.mono hWU)).clm_apply
      ((hq i).mono (hWU.trans H.isLift.2.1)))
    ((hq j).comp (H.isLift.2.2.2.1.continuousOn.mono hWU) (H.isLift.2.2.1.mono_left hWU)) hxW
  beta_reduce at h5
  rw [hΛ' _ (H.isRotation hxU), H.apply_eq hxU hx.2, hψ] at h5
  exact h5

end FurtherProofs.Orbifold.Official
