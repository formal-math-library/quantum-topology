/-
Gauss diagrams of a triangle of three arrows, in every order of the arcs and of the ends.
-/
import Canon.GaussDiagram.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Triangles of arrows

The third Reidemeister move on Gauss diagrams exchanges the two ends on each of three arcs `I`,
`J`, `K` that carry an arrow from `I` to `J`, an arrow from `I` to `K` and an arrow from `J` to
`K`.  This file writes out the Gauss diagrams on one circle that consist of such a triangle alone:
the three arcs in either cyclic order, the two ends on each arc in either order, and any signs.

## Main definitions

* `GaussDiagramB.orderSign`: the sign of an order of two ends.
* `GaussDiagramB.triangleWord`, `GaussDiagramB.triangleDiagram`: the triangles.
-/

namespace GaussDiagramB

/-- The sign `+1` for `true` and `-1` for `false`: the sign that records which of two ends comes
first on an arc. -/
abbrev orderSign (t : Bool) : ℤˣ := if t then 1 else -1

/-- The word of a triangle of three arrows on one circle.  The arc `I` carries the tails of the
arrows `0` and `1`, the arc `J` the head of `0` and the tail of `2`, the arc `K` the heads of `1`
and `2`: the arrow `0` runs from `I` to `J`, the arrow `1` from `I` to `K` and the arrow `2` from
`J` to `K`.  The arcs follow each other in the order `I`, `J`, `K` for `v = false` and in the
order `I`, `K`, `J` for `v = true`.  On `I` the end of the arrow `0` comes first exactly if `x`,
on `J` the end of the arrow `0` comes first exactly if `y`, and on `K` the end of the arrow `1`
comes first exactly if `z`. -/
abbrev triangleWord (v x y z : Bool) : List (Fin 3 × Bool) :=
  (if x then [tail (0 : Fin 3), tail 1] else [tail 1, tail 0]) ++
    if v then
      (if z then [head (1 : Fin 3), head 2] else [head 2, head 1]) ++
        (if y then [head (0 : Fin 3), tail 2] else [tail 2, head 0])
    else
      (if y then [head (0 : Fin 3), tail 2] else [tail 2, head 0]) ++
        (if z then [head (1 : Fin 3), head 2] else [head 2, head 1])

/-- The word of a triangle has no repetition. -/
theorem triangleWord_nodup : ∀ v x y z, (triangleWord v x y z : Cycle (Fin 3 × Bool)).Nodup := by
  decide

/-- Every arrow end lies on the one circle of a triangle. -/
theorem triangleWord_mem_iff :
    ∀ (v x y z : Bool) (e : Fin 3 × Bool),
      ∃ i : Fin 1, ∀ j : Fin 1, e ∈ (triangleWord v x y z : Cycle (Fin 3 × Bool)) ↔ j = i := by
  decide

/-- The Gauss diagram on one circle with the word `triangleWord v x y z` and the signs `s`: three
arcs with two ends each, and one arrow between each two of the arcs. -/
abbrev triangleDiagram (v x y z : Bool) (s : Fin 3 → ℤˣ) : GaussDiagramB 1 where
  arrows := 3
  circle := fun _ => ↑(triangleWord v x y z)
  sign := s
  nodup := fun _ => triangleWord_nodup v x y z
  mem_iff := triangleWord_mem_iff v x y z

end GaussDiagramB
