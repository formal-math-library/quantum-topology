/-
Two diagram codes that differ by turning over a disc with four ends.
-/
import Canon.Diagram.Basic

/-!
# Codes that differ by a mutation in a disc

Let a circle in the plane cross the diagram `D` in four points, none at a crossing and no two on
one arc, numbered counterclockwise.  Turning the disc by a half turn about one of the three axes
through its centre permutes the four points, carries the crossings inside to crossings and gives
a second diagram `D'`.  A half turn about an axis in the plane reverses the cyclic orders at
these crossings and exchanges over and under.

The axes are given by the permutation of the four points and the flag that says whether the turn
reverses the plane: `(k ↦ k + 2, false)`, `(k ↦ 1 - k, true)` or `(k ↦ 3 - k, true)`.

## Main definitions

* `Diagram.PD.DiscMutation D D'`: the data of such a change.
* `Diagram.PD.DiscMutation.cutEdge`: the arcs of `D` with those through the circle cut.
-/

namespace Diagram

namespace PD

/-- The data of a change of `D` into `D'` by turning over a disc: the correspondence of crossings
and darts, the crossings inside, the four darts at the inner and at the outer ends of the arcs
that cross the circle, the permutation of the four points and whether the plane is reversed. -/
structure DiscMutation (D D' : PD) where
  /-- The correspondence of crossings. -/
  crossing : D.Crossing ≃ D'.Crossing
  /-- The correspondence of darts. -/
  dart : D.Dart ≃ D'.Dart
  /-- Whether a crossing lies inside the disc. -/
  inside : D.Crossing → Bool
  /-- The inner end of each of the four arcs through the circle. -/
  innerEnd : ZMod 4 → D.Dart
  /-- The outer end of each of the four arcs through the circle. -/
  outerEnd : ZMod 4 → D.Dart
  /-- The permutation of the four points. -/
  perm : ZMod 4 → ZMod 4
  /-- Whether the turn reverses the orientation of the plane. -/
  reverses : Bool
  /-- The turn is about one of the three axes. -/
  axis : (reverses = false ∧ perm = fun k => k + 2) ∨
    (reverses = true ∧ (perm = (fun k => 1 - k) ∨ perm = fun k => 3 - k))
  /-- Corresponding darts are at corresponding crossings. -/
  dart_fst : ∀ d, (dart d).1 = crossing d.1
  /-- Cyclic orders are kept, and reversed inside the disc by a turn that reverses the plane. -/
  dart_rot : ∀ d, dart (D.rot d) =
    if inside d.1 && reverses then ((dart d).1, (dart d).2 - 1) else D'.rot (dart d)
  /-- Over and under are kept, and exchanged inside by a turn that reverses the plane. -/
  isOver_dart : ∀ d, D'.isOver (dart d) = (D.isOver d != (inside d.1 && reverses))
  /-- The four inner ends are different darts. -/
  innerEnd_injective : Function.Injective innerEnd
  /-- The inner ends lie inside. -/
  inside_innerEnd : ∀ k, inside (innerEnd k).1 = true
  /-- The outer ends lie outside. -/
  inside_outerEnd : ∀ k, inside (outerEnd k).1 = false
  /-- The inner and the outer end are the two ends of one arc. -/
  edge_innerEnd : ∀ k, D.edge (innerEnd k) = outerEnd k
  /-- No other arc crosses the circle. -/
  edge_crossing : ∀ d, inside (D.edge d).1 ≠ inside d.1 →
    ∃ k, d = innerEnd k ∨ d = outerEnd k
  /-- The turn joins the inner end at a point to the outer end at its image. -/
  edge_dart_innerEnd : ∀ k, D'.edge (dart (innerEnd k)) = dart (outerEnd (perm k))
  /-- The arcs off the circle are kept. -/
  edge_dart : ∀ d, inside (D.edge d).1 = inside d.1 → D'.edge (dart d) = dart (D.edge d)
  /-- Some checkerboard colouring agrees on the two sides of every segment of the circle. -/
  exists_colouring : ∃ χ : D.Dart → Bool, (∀ d, χ (D.rot (D.edge d)) = χ d) ∧
    (∀ d, χ (D.edge d) = !χ d) ∧ ∀ k, χ (outerEnd k) = χ (innerEnd (k + 1))
  /-- Neighbouring points of the circle border one face, unless they lie in different pieces. -/
  sameFace : ∀ k, (D.rotPerm * D.edgePerm).SameCycle (outerEnd k) (innerEnd (k + 1)) ∨
    ¬Relation.ReflTransGen (fun c c' => ∃ i, (D.edge (c, i)).1 = c')
      (innerEnd k).1 (innerEnd (k + 1)).1
  /-- The same in the turned code, where the inner end at a point comes from its image. -/
  sameFace_dart : ∀ k, (D'.rotPerm * D'.edgePerm).SameCycle (dart (outerEnd k))
      (dart (innerEnd (perm (k + 1)))) ∨
    ¬Relation.ReflTransGen (fun c c' => ∃ i, (D'.edge (c, i)).1 = c')
      (dart (outerEnd k)).1 (dart (outerEnd (k + 1))).1
  /-- Both codes have the same components without crossings. -/
  loops_eq : D'.loops = D.loops

namespace DiscMutation

variable {D D' : PD} (M : DiscMutation D D')

/-- The arcs with those through the circle cut at their middle: their ends go to themselves. -/
def cutEdge (d : D.Dart) : D.Dart :=
  if M.inside (D.edge d).1 = M.inside d.1 then D.edge d else d

/-- The state of `D'` that has the same smoothings as the state `s` of `D`. -/
def state : D.State ≃ D'.State :=
  Equiv.arrowCongr M.crossing (Equiv.refl Bool)

/-- The value of the corresponding state at the corresponding crossing. -/
@[simp]
theorem state_apply (s : D.State) (c : D.Crossing) : M.state s (M.crossing c) = s c := by
  simp [state]

end DiscMutation

end PD

end Diagram
