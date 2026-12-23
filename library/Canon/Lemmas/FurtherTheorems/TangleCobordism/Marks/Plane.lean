/-
The points of the plane at which the points of a link frame are drawn.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Frame

/-!
# Points of a link, drawn in the plane

The points of the components of the link of a frame are drawn at points of its diagram, and away
from the crossings different points are drawn at different points.

## Main definitions

* `FurtherTheorems.TangleCobordism.planePoint`: the point of the plane at which a point is drawn.
-/

open Diagram

namespace FurtherTheorems.TangleCobordism

variable {X : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X)

/-- The point of the plane at which a point of the link of a frame is drawn. -/
noncomputable def planePoint (x : CirclePoint F.n) : EuclideanSpace ℝ (Fin 2) :=
  (F.diagram.periodic x.1).lift x.2

/-- A point of the link is drawn at the point of the diagram with its parameter. -/
theorem planePoint_circlePoint (i : Fin F.n) (θ : ℝ) :
    planePoint F (circlePoint i θ) = F.diagram i θ :=
  (F.diagram.periodic i).lift_coe θ

/-- A point of the link is drawn at a crossing when it is the place of a dart. -/
theorem planePoint_mem_crossings_iff (x : CirclePoint F.n) :
    planePoint F x ∈ F.diagram.crossings ↔ x ∈ Set.range (dartPoint F) := by
  obtain ⟨i, θ, rfl⟩ := exists_circlePoint_eq x
  rw [planePoint_circlePoint, circlePoint_mem_range_iff]

/-- Points that are not drawn at a crossing are drawn at different points. -/
theorem eq_of_planePoint_eq {x y : CirclePoint F.n} (hx : x ∉ Set.range (dartPoint F))
    (h : planePoint F x = planePoint F y) : x = y := by
  obtain ⟨i, s, rfl⟩ := exists_circlePoint_eq x
  obtain ⟨j, t, rfl⟩ := exists_circlePoint_eq y
  rw [circlePoint_mem_range_iff] at hx
  rw [planePoint_circlePoint, planePoint_circlePoint] at h
  exact circlePoint_eq_iff.2 (not_not.1 fun h' => hx ⟨i, j, s, t, rfl, h.symm, h'⟩)

end FurtherTheorems.TangleCobordism
