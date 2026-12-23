/-
The circles that are left when the wide edges of a resolution are deleted.
-/
import Canon.Lemmas.Checks.Diagram.Proofs.CrossingBoxes
import Canon.Lemmas.KhovanovRozansky.ResolutionCircles
import Canon.Lemmas.KhovanovRozansky.Subdivision

/-!
# Deleting the wide edges of a resolution in the plane

A resolution of a link diagram replaces every crossing by two arcs or by a wide edge.  Deleting the
wide edges leaves disjoint circles in the plane, as many as
`KhovanovRozansky.ClosedGraph.numCirclesDeletingWideEdges` says.

## Main results

* `KhovanovRozansky.numCirclesDeletingWideEdges_markedResolution`: the circles of a state.
* `KhovanovRozansky.exists_boxes_numCirclesDeletingWideEdges`: the circles in the plane.
-/

open Set Diagram Checks.PlaneStates

namespace KhovanovRozansky

/-- The circles that are left when the wide edges of a resolution are deleted are the circles of
the state that smooths a crossing along the orientation, or against it at a wide edge. -/
theorem numCirclesDeletingWideEdges_markedResolution (P : PD) (o : P.Orientation) (r : P.Edge → ℕ)
    (s : Fin P.numCrossings → Bool) :
    (markedResolution P o r s).numCirclesDeletingWideEdges =
      P.numCircles (resolutionState P o s) :=
  (markedResolution.numCirclesDeletingWideEdges_subdivide _ r).trans
    (natCard_quot_joined_resolution P o s)

/-- **The circles that are left when all wide edges are deleted.**  Let `P` be the code of the plane
diagram `D`.  The crossings of `D` lie in disjoint boxes, in which `D` consists of the two axes.
Take a resolution of `D`, with any number of marks, and delete its wide edges: in the box of a
crossing with a wide edge one arc joins the two ends at which the strands leave and another the two
ends at which they arrive; in every other box two arcs join arriving ends to leaving ones.  This
picture is homeomorphic to `numCirclesDeletingWideEdges` circles. -/
theorem exists_boxes_numCirclesDeletingWideEdges {k : ℕ} {P : PD} {o : P.Orientation}
    {D : PlaneDiagram k} (h : P.Presents o D) :
    ∃ (x : P.Crossing → EuclideanSpace ℝ (Fin 2))
      (φ : P.Crossing → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
      BijOn x univ D.crossings ∧ IsBoxSystem D x φ ∧
        ∀ (r : P.Edge → ℕ) (s : Fin P.numCrossings → Bool),
          Nonempty (Fin (markedResolution P o r s).numCirclesDeletingWideEdges × Circle ≃ₜ
            ↥(((⋃ i, range (D i)) \ ⋃ c, φ c '' Icc (-1) 1) ∪
              ⋃ c, φ c '' (segment ℝ (1, 0) (0, if resolutionState P o s c then 1 else -1) ∪
                segment ℝ (-1, 0) (0, if resolutionState P o s c then -1 else 1)))) := by
  obtain ⟨x, φ, hx, hφ, H⟩ := exists_boxes_circles h
  refine ⟨x, φ, hx, hφ, fun r s => ?_⟩
  rw [numCirclesDeletingWideEdges_markedResolution]
  exact (H _).2

end KhovanovRozansky
