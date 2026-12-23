/-
Integrals over subsets under identifications of Riemannian manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationVolume

/-!
# Integrals under identifications

An identification of open sets of two Riemannian manifolds carries integrals over a subset to those
over its image.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.setIntegral_image`.
* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.eLpNorm_image`.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {W : Type*} [NormedAddCommGroup W]

/-- The volumes of a set and of its image are images of one measure. -/
private theorem MetricFrame.IsIdentification.exists_map_eq (h : T'.IsIdentification T j) {s : Set N}
    (hs : s ⊆ j.source) : ∃ μ : Measure j.source, T'.volume.restrict s = μ.map (↑) ∧
      T.volume.restrict (j '' s) = μ.map (j.source.domRestrict j) := by
  have h1 : MeasurableEmbedding (j.source.domRestrict j) :=
    j.isOpenEmbedding_restrict.measurableEmbedding
  have h2 := MeasurableEmbedding.subtype_coe j.open_source.measurableSet
  have h3 : T.volume.restrict j.target =
      (T'.volume.comap ((↑) : j.source → N)).map (j.source.domRestrict j) := by
    rw [← h.map_restrict, ← map_comap_subtype_coe j.open_source.measurableSet]
    refine AEMeasurable.map_map_of_aemeasurable ?_ h2.measurable.aemeasurable
    rw [map_comap_subtype_coe j.open_source.measurableSet]
    exact h.aemeasurable
  have h4 : j '' s ⊆ j.target := image_subset_iff.2 fun x hx => j.map_source (hs hx)
  have h5 : j.source.domRestrict j ⁻¹' (j '' s) = (↑) ⁻¹' s := by
    ext x
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩
    rwa [mem_preimage, ← j.injOn (hs hy) x.2 hyx]
  refine ⟨(T'.volume.comap (↑)).restrict ((↑) ⁻¹' s), ?_, ?_⟩
  · rw [← h2.restrict_map, map_comap_subtype_coe j.open_source.measurableSet,
      Measure.restrict_restrict_of_subset hs]
  · rw [← h5, ← h1.restrict_map, ← h3, Measure.restrict_restrict_of_subset h4]

/-- **The integral over the image of a set.** -/
theorem MetricFrame.IsIdentification.setIntegral_image [NormedSpace ℝ W]
    (h : T'.IsIdentification T j) {s : Set N} (hs : s ⊆ j.source) (f : M → W) :
    ∫ y in j '' s, f y ∂T.volume = ∫ x in s, f (j x) ∂T'.volume := by
  obtain ⟨μ, h1, h2⟩ := h.exists_map_eq hs
  rw [h1, h2, (MeasurableEmbedding.subtype_coe j.open_source.measurableSet).integral_map,
    j.isOpenEmbedding_restrict.measurableEmbedding.integral_map]
  rfl

/-- **The Lebesgue norm on the image of a set.** -/
theorem MetricFrame.IsIdentification.eLpNorm_image (h : T'.IsIdentification T j) {s : Set N}
    (hs : s ⊆ j.source) (f : M → W) (p : ℝ≥0∞) :
    eLpNorm f p (T.volume.restrict (j '' s)) = eLpNorm (f ∘ j) p (T'.volume.restrict s) := by
  obtain ⟨μ, h1, h2⟩ := h.exists_map_eq hs
  rw [h1, h2, (MeasurableEmbedding.subtype_coe j.open_source.measurableSet).eLpNorm_map_measure,
    j.isOpenEmbedding_restrict.measurableEmbedding.eLpNorm_map_measure]
  rfl

end FurtherProofs.InstantonKnot
