/-
The volume of a window of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Window

/-!
# The volume of a window

The volume of an orbifold, restricted to a window, is that of the window.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsWindow.map_volume`: the volume of a window.
* `FurtherProofs.Orbifold.MetricBundle.IsWindow.integral_extend`,
  `FurtherProofs.Orbifold.MetricBundle.IsWindow.eLpNorm_extend`: integrals and norms of functions
  extended by zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle.IsWindow

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] {n : ℕ} {T : MetricFrame I X n} {S : InstantonKnot.MetricFrame I' N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {G : InstantonKnot.MetricBundle S V} {e : N → X} (h : F.IsWindow G e)
include h

/-- The volumes agree near each point. -/
private theorem exists_restrict_eq (x : N) : ∃ U ∈ 𝓝 x, (S.volume.map e).restrict (e '' U) =
    (T.volume.restrict (range e)).restrict (e '' U) := by
  obtain ⟨j, h1, -, h3, h4⟩ := h.exists_sheet (proj_lift (e x))
  have he := h.isOpenEmbedding.measurableEmbedding
  have hi := h.isOpenEmbedding.injective
  have h5 : proj '' j.target = e '' j.source := by
    rw [← j.image_source_eq_target, image_image]
    exact image_congr h3
  have h6 : InjOn (proj : Cover I X → X) j.target := fun y hy z hz hyz => by
    have h7 := h3 _ (j.map_target hy)
    have h8 := h3 _ (j.map_target hz)
    rw [j.right_inv hy] at h7
    rw [j.right_inv hz] at h8
    rw [← j.right_inv hy, ← j.right_inv hz, hi (h7.symm.trans (hyz.trans h8))]
  refine ⟨j.source, j.open_source.mem_nhds h1, ?_⟩
  rw [Measure.restrict_restrict (he.measurableSet_image.2 j.open_source.measurableSet),
    inter_eq_left.2 (image_subset_range _ _), ← h5, ← T.map_restrict_of_injOn j.open_target h6, h5,
    ← h4.toIsIdentification.map_restrict, he.restrict_map, hi.preimage_image,
    AEMeasurable.map_map_of_aemeasurable continuous_proj.measurable.aemeasurable
      h4.toIsIdentification.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem j.open_source.measurableSet] with z hz using (h3 z hz).symm

/-- **The volume of a window.** -/
theorem map_volume : S.volume.map e = T.volume.restrict (range e) := by
  have he := h.isOpenEmbedding.measurableEmbedding
  choose U hU h1 using h.exists_restrict_eq
  obtain ⟨s, hs, h2⟩ := countable_cover_nhds_of_sigmaCompact hU
  have := hs.to_subtype
  have h3 : ⋃ x : s, e '' U x = range e := by
    rw [← image_iUnion, iUnion_subtype, h2, image_univ]
  have h4 := Measure.restrict_iUnion_congr.2 fun x : s => h1 x
  rwa [h3, he.restrict_map, preimage_range, Measure.restrict_univ, Measure.restrict_restrict
    he.measurableSet_range, inter_self] at h4

/-- The integral of a function extended by zero. -/
theorem integral_extend {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : N → W) :
    ∫ x, Function.extend e f 0 x ∂T.volume = ∫ x, f x ∂S.volume := by
  have h1 : ∀ x ∉ range e, Function.extend e f 0 x = 0 := fun x => Function.extend_apply' _ _ x
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h1, ← h.map_volume,
    h.isOpenEmbedding.measurableEmbedding.integral_map]
  exact integral_congr_ae (ae_of_all _ fun x => h.isOpenEmbedding.injective.extend_apply _ _ _)

/-- The norm of the restriction of a function. -/
theorem eLpNorm_comp_le (f : X → ℝ≥0∞) (p : ℝ≥0∞) :
    eLpNorm (f ∘ e) p S.volume ≤ eLpNorm f p T.volume := by
  rw [← h.isOpenEmbedding.measurableEmbedding.eLpNorm_map_measure, h.map_volume]
  exact eLpNorm_mono_measure f Measure.restrict_le_self

/-- The norm of a function extended by zero. -/
theorem eLpNorm_extend (f : N → ℝ≥0∞) (p : ℝ≥0∞) :
    eLpNorm (Function.extend e f 0) p T.volume = eLpNorm f p S.volume := by
  have he := h.isOpenEmbedding.measurableEmbedding
  have h1 : (range e).indicator (Function.extend e f 0) = Function.extend e f 0 :=
    indicator_eq_self.2 fun x hx => by_contra fun h2 => hx (Function.extend_apply' _ _ x h2)
  have h2 : Function.extend e f 0 ∘ e = f :=
    funext fun x => h.isOpenEmbedding.injective.extend_apply _ _ _
  rw [← h1, eLpNorm_indicator_eq_eLpNorm_restrict he.measurableSet_range, ← h.map_volume,
    he.eLpNorm_map_measure, h2]

end FurtherProofs.Orbifold.MetricBundle.IsWindow
