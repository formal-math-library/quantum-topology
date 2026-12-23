/-
Diagrams without crossings.
-/
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.Presents

/-!
# Diagrams without crossings

The loops of such a diagram are the components of its link, and the unknot has such a diagram.

## Main results

* `KhovanovRozansky.loops_eq_of_isDiagramOf_of_numCrossings_eq_zero`: as many loops as components.
* `KhovanovRozansky.exists_isDiagramOf_unknot`: the unknot has a diagram without crossings.
-/

open scoped Manifold

namespace KhovanovRozansky

attribute [local instance 2000] chartedSpaceSelf

variable {k : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
  {D : Diagram.PD} {o : D.Orientation}

/-- A diagram without crossings of a link with `k` components has `k` loops. -/
theorem loops_eq_of_isDiagramOf_of_numCrossings_eq_zero (hD : D.IsDiagramOf o L)
    (hc : D.numCrossings = 0) : D.loops = k := by
  obtain ⟨P, hP, -⟩ := hD
  have h0 : P.crossings = ∅ := by
    rw [← Diagram.PlaneDiagram.crossingNumber_eq_zero_iff, ← hP.numCrossings_eq, hc]
  rw [hP.loops_eq, h0]
  simp

/-- The unknot has a diagram without crossings. -/
theorem exists_isDiagramOf_unknot :
    ∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o Knot.unknot ∧ D.numCrossings = 0 := by
  obtain ⟨D, o, h⟩ := Diagram.PD.exists_presents Diagram.Example.roundPlane
  refine ⟨D, o, h.isDiagramOf Diagram.Example.roundPlane_isProjectionOf_unknot, ?_⟩
  rw [h.numCrossings_eq, Diagram.PlaneDiagram.crossingNumber_eq_zero_iff,
    Diagram.Example.roundPlane_crossings]

end KhovanovRozansky
