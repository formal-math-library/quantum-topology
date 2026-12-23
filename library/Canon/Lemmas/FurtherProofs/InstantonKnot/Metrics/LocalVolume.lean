/-
Metrics which agree on a set have the same volume there.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Basic

/-!
# The volumes of two metrics on a set

If two metrics agree on a set, then so do their volumes.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}

/-- **The volumes of two metrics which agree on a set** are the same there. -/
theorem MetricFrame.Stretch.restrict_volume (G : T.Stretch) {s : Set M} (hs : MeasurableSet s)
    (h : ∀ x ∈ s, G.toFun x = 1) : (T.stretch G).volume.restrict s = T.volume.restrict s := by
  rw [G.volume_stretch, restrict_withDensity hs]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [ae_restrict_mem hs] with x hx
  simp [h x hx]

end FurtherProofs.InstantonKnot
