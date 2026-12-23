/-
Standard tangles of the moves and what is asked of them.
-/
import Canon.Lemmas.FloerLinks.MoveStep.MoveMaps

/-!
# Models of the moves

A model of a move is a pair of tangles in a round disc with maps of the move whatever lies
outside.  A first move has four types (the sign of the crossing, and whether it is first passed
on the over branch), a second move four (parallel or not, and the sign of the crossing that the
over arc meets first) and a third move one, with three positive crossings.

## Main definitions and results

* `FloerLinks.MovePlacement.IsMoveModel`: a model.
* `FloerLinks.MovePlacement.HasKinkType`, `…HasBigonType`, `…HasTriangleType`: the types.
* `FloerLinks.MovePlacement.HasMoveModels`: every type has a model.
-/

noncomputable section

open GlFoam FoamCat

namespace FloerLinks.MovePlacement

/-- The sides `S` and `S'` of a move in the round disc of radius `r` about `c`, with maps whatever
lies outside. -/
structure IsMoveModel (N : ℕ) (S S' : DrawnDiagram) (c : ℝ × ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  agree : AgreeOutside S S' (roundDisc c r) 0
  apart : CrossingsApart S
  apart' : CrossingsApart S'
  touches : TouchesRimAtEnds S (roundDisc c r)
  touches' : TouchesRimAtEnds S' (roundDisc c r)
  shape : IsStepShape S S' (roundDisc c r) 0
  maps : HasLocalMaps N S S' (roundDisc c r)

/-- Each crossing in the disc is positive exactly if `pos`, and is first passed on its over
branch exactly if `first`. -/
def HasKinkType (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) (pos first : Bool) : Prop :=
  ∀ x : Fin D.numCrossings, m ≤ (x : ℕ) →
    (D.IsPositive x ↔ pos = true) ∧ (Precedes D U (D.overEdge x) (D.underEdge x) ↔ first = true)

/-- Of two crossings in the disc, the one met first on the over arc is positive exactly if
`pos`, and it is met first on the under arc exactly if `parallel`. -/
def HasBigonType (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) (parallel pos : Bool) : Prop :=
  ∀ x y : Fin D.numCrossings, m ≤ (x : ℕ) → m ≤ (y : ℕ) → x ≠ y →
    Precedes D U (D.overEdge x) (D.overEdge y) →
    (D.IsPositive x ↔ pos = true) ∧
      (Precedes D U (D.underEdge x) (D.underEdge y) ↔ parallel = true)

/-- The crossings of the top with the middle, the top with the bottom and the middle with the
bottom arc have the signs `tm`, `tb`, `mb`, and the top arc meets the middle one first. -/
def HasTriangleType (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) (tm tb mb : Bool) : Prop :=
  ∀ x y z, IsLayered D U m x y z →
    ((D.IsPositive x ↔ tm = true) ∧ (D.IsPositive y ↔ tb = true) ∧
      (D.IsPositive z ↔ mb = true)) ∧ Precedes D U (D.overEdge x) (D.overEdge y)

/-- There are models of first and second moves of every type, the crossings being in the second
tangle, and of third moves with three positive crossings. -/
def HasMoveModels (N : ℕ) : Prop :=
  (∀ pos first : Bool, ∃ S S' c r, IsMoveModel N S S' c r ∧
    IsMoveShape S' (roundDisc c r) 0 1 1 ∧ HasKinkType S' (roundDisc c r) 0 pos first) ∧
  (∀ parallel pos : Bool, ∃ S S' c r, IsMoveModel N S S' c r ∧
    IsMoveShape S' (roundDisc c r) 0 2 2 ∧ HasBigonType S' (roundDisc c r) 0 parallel pos) ∧
  ∃ S S' c r, IsMoveModel N S S' c r ∧
    IsMoveShape S (roundDisc c r) 0 3 3 ∧ HasTriangleType S (roundDisc c r) 0 true true true

end FloerLinks.MovePlacement

end
