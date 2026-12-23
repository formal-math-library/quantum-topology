/-
Marked connections exist for every closed curve of a closed oriented three-manifold.
-/
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.DirectedLine

/-!
# Marked connections exist

Each closed curve of a closed oriented three-manifold is the place where the first projection of
some field of complex lines vanishes.  So it marks a connection.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_isLineOf`: each closed curve has lines.
* `FurtherProofs.InstantonKnot.Official.nonempty_markedConnection`: the marked connection.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis.Marking

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (o : Manifold.Orientation (𝓡 3) M) {θ : M → ℂ} {w : Set M}
  (hw : InstantonFloer.Admissible.IsTransverseCurve (𝓡 3) θ w)
include o hw

/-- **The lines of a closed curve** in a closed oriented three-manifold. -/
theorem exists_isLineOf : ∃ P : M → Matrix (Fin 2) (Fin 2) ℂ, IsLineOf (𝓡 3) w P := by
  obtain ⟨n, c, h1, h2, h3, h4⟩ := hw
  exact (IsCircles.exists_isLineOf ⟨h1, h2, h3, fun k t => (h4 k t).1⟩ o).imp fun _ h => h.1

/-- **Marked connections exist** for every closed curve of a closed oriented three-manifold with
charts on convex domains. -/
theorem nonempty_markedConnection {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
    (hA : ∀ i, Convex ℝ (A.domain i)) : Nonempty (MarkedConnection A univ w) := by
  obtain ⟨P, hP⟩ := exists_isLineOf o hw
  obtain ⟨s, hs⟩ := exists_lineFrames_of_isLineField hP.toIsLineField hA
  obtain ⟨L, hL⟩ := hP.exists_isMarking s hs
  exact ⟨⟨s.bundle, s.form, s.isConnection_form, L, hL⟩⟩

end FurtherProofs.InstantonKnot.Official
