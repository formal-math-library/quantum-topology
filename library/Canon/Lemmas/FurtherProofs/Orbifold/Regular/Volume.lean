/-
The volume of the regular part of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Bundle

/-!
# The volume of the regular part

The other points of an orbifold form a null set, so integrals over the regular part are integrals
over the orbifold.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.measurePreserving_val`
-/

open scoped Manifold ContDiff ENNReal
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

namespace MetricFrame

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [I.Boundaryless]
  (T : MetricFrame I X n)

/-- Where the projection is injective it keeps the volume. -/
theorem map_restrict_of_injOn {W : Set (Cover I X)} (hW : IsOpen W)
    (h : InjOn (proj : Cover I X → X) W) :
    (T.cover.volume.restrict W).map proj = T.volume.restrict (proj '' W) := by
  have hp : Measurable (proj : Cover I X → X) := continuous_proj.measurable
  ext B hB
  have h1 := (hp hB).inter hW.measurableSet
  have h2 := hB.inter (isOpenMap_proj W hW).measurableSet
  rw [Measure.map_apply hp hB, Measure.restrict_apply (hp hB), Measure.restrict_apply hB,
    ← lintegral_indicator_one h1, T.lintegral_cover (measurable_one.indicator h1),
    ← lintegral_indicator_one h2]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ B ∩ proj '' W
  · rw [indicator_of_mem hx]
    obtain ⟨hxB, y, hy, rfl⟩ := hx
    rw [tsum_eq_single (⟨y, rfl⟩ : (proj ⁻¹' {proj y} : Set (Cover I X))) fun z hz =>
      indicator_of_notMem (fun hz' => hz (Subtype.ext (h hz'.2 hy z.2))) _]
    exact indicator_of_mem (s := proj ⁻¹' B ∩ W) ⟨hxB, hy⟩ _
  · rw [indicator_of_notMem hx]
    refine ENNReal.tsum_eq_zero.2 fun y => indicator_of_notMem (fun hy => hx ?_) _
    rw [← show proj (y : Cover I X) = x from y.2]
    exact ⟨hy.1, mem_image_of_mem _ hy.2⟩

/-- The volume of the part of the orbifold in a sheet. -/
private theorem map_restrict_sheet (c : Center I X) :
    (T.onRegular.volume.restrict (sheet c).source).map val =
      T.volume.restrict (val '' (sheet c).source) := by
  have h := isSheet_sheet c
  have h1 := T.isIdentification_sheet h
  have h2 : InjOn (proj : Cover I X → X) (sheet c).target := fun u hu v hv huv => by
    have h3 := h _ ((sheet c).map_target hv)
    rw [(sheet c).right_inv hv] at h3
    exact (h.apply_eq hu (huv.trans h3)).symm.trans ((sheet c).right_inv hv)
  have h3 : proj '' (sheet c).target = val '' (sheet c).source := by
    rw [← (sheet c).image_source_eq_target, image_image]
    exact image_congr h
  rw [← h3, ← T.map_restrict_of_injOn (sheet c).open_target h2, ← h1.map_restrict,
    AEMeasurable.map_map_of_aemeasurable continuous_proj.aemeasurable h1.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem (sheet c).open_source.measurableSet] with x hx using (h x hx).symm

/-- **Integrals over the regular part** are integrals over the orbifold. -/
theorem measurePreserving_val :
    MeasurePreserving (val : RegularPart I X → X) T.onRegular.volume T.volume := by
  refine ⟨measurable_subtype_coe, ?_⟩
  have h1 : T.onRegular.volume = T.volume.comap (val : RegularPart I X → X) := by
    refine (Measure.ext_iff_of_iUnion_eq_univ (s := fun c : Center I X => (sheet c).source)
      (eq_univ_of_forall fun x => mem_iUnion.2 (exists_mem_sheet x))).2 fun c => ?_
    rw [isOpenEmbedding_val.measurableEmbedding.restrict_comap, ← T.map_restrict_sheet,
      isOpenEmbedding_val.measurableEmbedding.comap_map]
  rw [h1, isOpenEmbedding_val.measurableEmbedding.map_comap]
  refine Measure.restrict_eq_self_of_ae_mem (T.ae_volume_iff.2 ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular] with y hy
  exact ⟨below y (not_not.1 hy), rfl⟩

end MetricFrame

end FurtherProofs.Orbifold
