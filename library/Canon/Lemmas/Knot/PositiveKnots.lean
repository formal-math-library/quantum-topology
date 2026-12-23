import Canon.Knot.Positive
import Canon.Lemmas.Knot.PositiveDiagrams

/-!
# Positive knots have positive diagrams

The sign of a crossing of a knot diagram is the same for both directions of the knot, so whether a
knot is positive can be read from its diagrams without directions.

## Main statements

* `Knot.isPositive_iff_exists_diagram`.
-/

open scoped Manifold

namespace Knot

/-- A knot in the three-sphere is positive exactly when one of its diagrams has positive crossings
only, whichever way the knot runs through the diagram. -/
theorem isPositive_iff_exists_diagram
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsPositive K ↔ ∃ P : Diagram.PD, (∃ o, P.IsDiagramOfSphere o K) ∧ ∀ o, P.IsPositive o :=
  ⟨fun ⟨P, _, h, hP⟩ => ⟨P, ⟨_, h⟩, fun o => (h.isPositive_iff_of_knot o).2 hP⟩,
    fun ⟨P, ⟨o, h⟩, hP⟩ => ⟨P, o, h, hP o⟩⟩

end Knot
