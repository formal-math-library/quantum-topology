import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Published.Diagram.Trefoil

/-!
# The standard diagrams of the trefoil knots

`Diagram.Example.trefoilPlane` and `Published.Diagram.leftTrefoilDiagram` are both the vertical
projection of the left trefoil, so they are one plane diagram. The codes
`Diagram.Example.trefoilCode` and `Published.Diagram.trefoilCode` number the four ends at a crossing
from different ends on, and they give opposite names to the two trefoils: for the first one `true`
is the left-handed trefoil, for the second one the right-handed trefoil.

## Main results

* `Published.Links.Trefoil.trefoilPlane_eq`: the plane diagrams are equal.
* `Published.Links.Trefoil.trefoilCode_iso`: the codes differ by a relabelling.
-/

open Diagram

namespace Published.Links.Trefoil

/-- Two plane diagrams that are the vertical projection of one parametrized link are equal. -/
theorem eq_of_isProjectionOf {n : ℕ} {D D' : PlaneDiagram n}
    {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (h' : D'.IsProjectionOf L) : D = D' := by
  have key : ∀ {D D' : PlaneDiagram n}, D.IsProjectionOf L → D'.IsProjectionOf L →
      ∀ i s, D.IsOver i s → D'.IsOver i s := by
    intro D D' h h' i s hs
    obtain ⟨j, t, hst, hne⟩ := D.isOver_crossing' i s hs
    refine (h'.2 i j s t ?_ hne).2 ((h.2 i j s t hst hne).1 hs)
    rw [h'.1, h'.1, ← h.1, ← h.1]
    exact hst
  exact PlaneDiagram.ext (fun i t => (h.1 i t).trans (h'.1 i t).symm)
    fun i t => ⟨key h h' i t, key h' h i t⟩

/-- `Diagram.Example.trefoilPlane` agrees with `Published.Diagram.leftTrefoilDiagram`: they are the
same plane diagram, curve and crossings. -/
theorem trefoilPlane_eq : Example.trefoilPlane = Published.Diagram.leftTrefoilDiagram :=
  eq_of_isProjectionOf Example.trefoilPlane_isProjectionOf
    (PlaneDiagram.isProjectionOf_ofLink _ _ _ _)

/-- `Diagram.Example.trefoilCode` agrees with `Published.Diagram.trefoilCode` up to a relabelling of
the crossings and their ends, when `true` is the left-handed trefoil for the first one and the
right-handed trefoil for the second one. -/
theorem trefoilCode_iso (b : Bool) :
    (Example.trefoilCode b).Iso (Published.Diagram.trefoilCode !b) := by
  decide +revert

/-- With the other choice of the names the two codes do not agree: they are those of a trefoil and
of its mirror image. -/
theorem trefoilCode_not_iso (b : Bool) :
    ¬ (Example.trefoilCode b).Iso (Published.Diagram.trefoilCode b) := by
  decide +revert

end Published.Links.Trefoil
