/-
The volume of a Riemannian orbifold.
-/
import Canon.Lemmas.MeasureTheory.QuotientMeasure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Uniformized

/-!
# The volume of a Riemannian orbifold

The volume of a Riemannian orbifold is that of a set with one point over each point of the orbifold.
So an integral over the manifold is an integral over the orbifold of sums over the fibres.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.volume`: the volume.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.lintegral_cover`: integrals over the manifold.
* `FurtherProofs.Orbifold.MetricFrame.ae_volume_iff`: null sets.
* `FurtherProofs.Orbifold.MetricFrame.map_restrict_of_isUniformized`: the volume of the image of
  a uniformised set.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Module MeasureTheory Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

namespace MetricFrame

variable (T : MetricFrame I X n)

/-- A move restricted to the regular points keeps the frame. -/
theorem isIdentification_move (m : Move I X) : T.cover.IsIdentification T.cover
    ((move m).restrOpen regular isOpen_regular) where
  contMDiffOn := (contMDiffOn_move m).mono inter_subset_left
  contMDiffOn_symm := (contMDiffOn_move_symm m).mono inter_subset_left
  mfderiv_frame i _ hy := T.mfderiv_frame i ⟨hy.1, .inl hy.2⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- The points that are not regular form a null set. -/
theorem volume_cover_compl_regular : T.cover.volume regularᶜ = 0 := by
  refine measure_null_of_locally_null _ fun c _ => ⟨regularᶜ ∩ (chartAt H c).source,
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (chart_source_mem_nhds H c)),
    ?_⟩
  have hs : MeasurableSet (regularᶜ ∩ (chartAt H c).source) :=
    isOpen_regular.measurableSet.compl.inter (chartAt H c).open_source.measurableSet
  rw [frameVolume_apply_of_subset _ c hs inter_subset_right, chartVolume_apply _ c hs]
  refine setLIntegral_measure_zero _ _ (measure_mono_null ?_ (null_compl_regular c))
  exact fun z hz => ⟨hz.1, hz.2.1⟩

private theorem volume_cover_preimage :
    T.cover.volume (proj ⁻¹' (lift ⁻¹' (regular : Set (Cover I X))ᶜ)) = 0 :=
  measure_mono_null (fun _ hy h => hy (lift_mem_regular_iff.2 h)) T.volume_cover_compl_regular

/-- The Riemannian volume: that of the points which are chosen over those of the orbifold. -/
def volume [MeasurableSpace X] [BorelSpace X] : Measure X :=
  (T.cover.volume.restrict (range lift)).map proj

variable [MeasurableSpace X] [BorelSpace X] [I.Boundaryless]

/-- **Integrals over the manifold**: sum over the fibres and integrate over the orbifold. -/
theorem lintegral_cover {f : Cover I X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂T.cover.volume =
      ∫⁻ x, ∑' y : (proj ⁻¹' {x} : Set (Cover I X)), f y ∂T.volume := by
  refine lintegral_eq_lintegral_tsum_fiber
    (c := fun m : Move I X => (move m).restrOpen regular isOpen_regular)
    continuous_proj.measurable measurable_lift proj_lift
    (measurable_lift isOpen_regular.measurableSet.compl) T.volume_cover_preimage
    (fun m => (T.isIdentification_move m).map_restrict) (fun m y hy => proj_move m hy.1)
    (fun y hy => ⟨base y, ⟨lift_mem_source y, not_not.1 hy⟩, move_base y⟩) hf

omit [I.Boundaryless] in
/-- The volume of the orbifold is carried to that of the chosen points. -/
theorem map_lift_volume : T.volume.map lift = T.cover.volume.restrict (range lift) := by
  have h : Measurable (proj : Cover I X → X) := continuous_proj.measurable
  rw [volume, Measure.map_map measurable_lift h]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem (measurableSet_range_of_section h measurable_lift proj_lift)]
  rintro _ ⟨x, rfl⟩
  exact congrArg lift (proj_lift x)

/-- The projection is measurable up to null sets. -/
theorem quasiMeasurePreserving_proj :
    Measure.QuasiMeasurePreserving (proj : Cover I X → X) T.cover.volume T.volume := by
  have h : Measurable (proj : Cover I X → X) := continuous_proj.measurable
  refine ⟨h, Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_⟩
  rw [Measure.map_apply h hB, ← lintegral_indicator_one (h hB),
    T.lintegral_cover (measurable_one.indicator (h hB)), lintegral_eq_zero_of_ae_eq_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
  refine ENNReal.tsum_eq_zero.2 fun y => indicator_of_notMem (fun hy => hx ?_) _
  exact (show proj (y : Cover I X) = x from y.2) ▸ mem_preimage.1 hy

/-- **Null sets** are those over which there are null sets. -/
theorem ae_volume_iff {p : X → Prop} :
    (∀ᵐ x ∂T.volume, p x) ↔ ∀ᵐ y ∂T.cover.volume, p (proj y) := by
  refine ⟨T.quasiMeasurePreserving_proj.ae, fun h => ?_⟩
  have h1 : ∀ᵐ y ∂T.volume.map lift, p (proj (y : Cover I X)) := by
    rw [T.map_lift_volume]
    exact ae_restrict_of_ae h
  simpa only [proj_lift] using ae_of_ae_map measurable_lift.aemeasurable h1

omit [I.Boundaryless] in
/-- The choice of points is measurable up to null sets. -/
theorem quasiMeasurePreserving_lift :
    Measure.QuasiMeasurePreserving (lift : X → Cover I X) T.volume T.cover.volume :=
  ⟨measurable_lift, T.map_lift_volume ▸ Measure.restrict_le_self.absolutelyContinuous⟩

/-- Measurable functions on the orbifold are those which are measurable on the manifold. -/
theorem aestronglyMeasurable_iff {V : Type*} [TopologicalSpace V] {f : X → V} :
    AEStronglyMeasurable f T.volume ↔ AEStronglyMeasurable (f ∘ proj) T.cover.volume := by
  refine ⟨fun h => h.comp_quasiMeasurePreserving T.quasiMeasurePreserving_proj, fun h => ?_⟩
  have h1 := h.comp_quasiMeasurePreserving T.quasiMeasurePreserving_lift
  have h2 : (f ∘ proj) ∘ (lift : X → Cover I X) = f := funext fun x => congrArg f (proj_lift x)
  rwa [h2] at h1

/-- The image of a set is not larger than the set. -/
theorem volume_image_le {s : Set (Cover I X)} (hs : MeasurableSet s)
    (hs' : MeasurableSet (proj '' s)) : T.volume (proj '' s) ≤ T.cover.volume s := by
  rw [← lintegral_indicator_one hs, T.lintegral_cover (measurable_one.indicator hs),
    ← lintegral_indicator_one hs']
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ proj '' s
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [indicator_of_mem (mem_image_of_mem _ hy)]
    refine le_trans ?_ (ENNReal.le_tsum (⟨y, rfl⟩ : (proj ⁻¹' {proj y} : Set (Cover I X))))
    rw [indicator_of_mem hy]
    exact le_rfl
  · rw [indicator_of_notMem hx]
    exact zero_le

/-- The volume is finite near every point. -/
instance isLocallyFiniteMeasure_volume : IsLocallyFiniteMeasure T.volume := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs, h1, h2⟩ := T.cover.volume.exists_isOpen_measure_lt_top (lift x)
  have h3 := isOpenMap_proj s h1
  exact ⟨proj '' s, h3.mem_nhds ⟨_, hs, proj_lift x⟩,
    (T.volume_image_le h1.measurableSet h3.measurableSet).trans_lt h2⟩

/-- The volume is positive on open sets. -/
instance isOpenPosMeasure_volume : T.volume.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ h0 => ?_⟩
  have h1 := (T.ae_volume_iff (p := fun x => x ∉ U)).1 (measure_eq_zero_iff_ae_notMem.1 h0)
  have h2 : lift x ∈ (proj ⁻¹' U : Set (Cover I X)) := by rwa [mem_preimage, proj_lift]
  exact (hU.preimage continuous_proj).measure_ne_zero T.cover.volume ⟨_, h2⟩
    (measure_eq_zero_iff_ae_notMem.2 h1)

/-- If the regular fibres which meet an open set have `k` points in it, then the projection carries
the volume of the set to `k` times that of its image. -/
theorem map_restrict_of_encard_eq {W : Set (Cover I X)} (hW : IsOpen W) {k : ℕ}
    (h : ∀ u ∈ W, u ∈ regular → (W ∩ proj ⁻¹' {proj u}).encard = k) :
    (T.cover.volume.restrict W).map proj = (k : ℝ≥0∞) • T.volume.restrict (proj '' W) := by
  refine map_restrict_eq_smul
    (c := fun m : Move I X => (move m).restrOpen regular isOpen_regular)
    continuous_proj.measurable measurable_lift proj_lift
    (measurable_lift isOpen_regular.measurableSet.compl) T.volume_cover_preimage
    (fun m => (T.isIdentification_move m).map_restrict) (fun m y hy => proj_move m hy.1)
    (fun y hy => ⟨base y, ⟨lift_mem_source y, not_not.1 hy⟩, move_base y⟩) hW.measurableSet
    (isOpenMap_proj W hW).measurableSet ?_
  refine T.ae_volume_iff.2 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular] with y hy
  rintro ⟨u, hu, huy⟩
  rw [← huy]
  refine h u hu (lift_mem_regular_iff.1 ?_)
  rw [huy]
  exact lift_mem_regular_iff.2 (not_not.1 hy)

/-- **Uniformised sets**: the projection carries the volume of the set to a multiple of that of the
orbifold. -/
theorem map_restrict_of_isUniformized {W : Set (Cover I X)} {s : Finset (Move I X)}
    (h : IsUniformized W s) : (T.cover.volume.restrict W).map proj =
      (s.card : ℝ≥0∞) • T.volume.restrict (proj '' W) :=
  T.map_restrict_of_encard_eq h.isOpen fun _ => h.encard_eq

end MetricFrame

end FurtherProofs.Orbifold
