/-
The faces of the cells of the diagonal piece.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Cells

/-!
# Faces of the diagonal piece

An inner cell is a square, a cell at the top extra point a triangle, and a cell on the right has
two corners in the piece, between which the circuit leaves and comes back.

## Main definitions

* `FloerTheory.DiagonalPiece.topCorner`, `FloerTheory.DiagonalPiece.sideCorner`: the first corner in
  the piece after an extra point.

## Main statements

* `FloerTheory.DiagonalPiece.inner_square`, `FloerTheory.DiagonalPiece.top_triangle`,
  `FloerTheory.DiagonalPiece.side_pair`: the faces.
-/

namespace FloerTheory.DiagonalPiece

open BorderedFloer BorderedFloer.CurvePairing

/-- The corner in the piece after the corner `j` at the top extra point. -/
def topCorner (j : ZMod 4) : Path × ZMod 4 :=
  ((topTarget j).1, (topTarget j).2 - 1)

/-- The corner in the piece after a reflected row has come in from the end `i` on the right. -/
def sideCorner (i : ZMod 4) : Path × ZMod 4 :=
  ((sideTarget i).1, (sideTarget i).2 - 1)

/-- The next corner inside the piece. -/
def pieceNext (s : Path × ZMod 4) : Option (Path × ZMod 4) :=
  Sum.elim (fun t => some (t.1, t.2 - 1)) (fun _ => none) (pathEdge s.1 s.2)

/-- Inner cells are squares. -/
theorem inner_square : ∀ s : Path × ZMod 4,
    ¬IsOuterCell (cornerCell s.1 s.2) → (cornerCell s.1 s.2).1 ≠ 0 →
      (cornerCell s.1 s.2).2 ≠ 3 →
      (((pieceNext s).bind pieceNext).bind pieceNext).bind pieceNext = some s ∧
        (pieceNext s).bind pieceNext ≠ some s ∧ ((pieceNext s).bind pieceNext).isSome := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- The cell at an unmarked corner of the top extra point is a triangle. -/
theorem top_triangle : ∀ i : ZMod 4, i ≠ 0 →
    ∃ t, pieceNext (topCorner i) = some t ∧ pathEdge t.1 t.2 = Sum.inr (Sum.inl (i + 1)) ∧
      t ≠ topCorner i := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- The corners of a cell at the top extra point. -/
theorem top_corners : ∀ s : Path × ZMod 4,
    ¬IsOuterCell (cornerCell s.1 s.2) → (cornerCell s.1 s.2).1 = 0 →
      ∃ i : ZMod 4, i ≠ 0 ∧ (cornerCell s.1 s.2).2 ≠ 3 ∧
        (s = topCorner i ∨ pieceNext (topCorner i) = some s) := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- A cell on the right has two corners in the piece. -/
theorem side_pair : ∀ i : ZMod 4, i ≠ 0 →
    ∃ t, pieceNext (sideCorner i) = some t ∧ pathEdge t.1 t.2 = Sum.inr (Sum.inr (i + 1)) ∧
      t ≠ sideCorner i := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- The corners of a cell on the right. -/
theorem side_corners : ∀ s : Path × ZMod 4,
    ¬IsOuterCell (cornerCell s.1 s.2) → (cornerCell s.1 s.2).2 = 3 →
      endOfSide (cornerCell s.1 s.2).1 ≠ 0 ∧
        (s = sideCorner (endOfSide (cornerCell s.1 s.2).1) ∨
          pieceNext (sideCorner (endOfSide (cornerCell s.1 s.2).1)) = some s) := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- Only the cell at the base point is outer among the cells at the top. -/
theorem cornerCell_topCorner : ∀ i : ZMod 4,
    (IsOuterCell (cornerCell (topCorner i).1 (topCorner i).2) ↔ i = 0) ∧
      (i ≠ 0 → (cornerCell (topCorner i).1 (topCorner i).2).2 ≠ 3) := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- The first corners on the right lie in the cells named by their ends. -/
theorem cornerCell_sideCorner : ∀ i : ZMod 4,
    (IsOuterCell (cornerCell (sideCorner i).1 (sideCorner i).2) ↔ i = 0) ∧
      (i ≠ 0 → (cornerCell (sideCorner i).1 (sideCorner i).2).2 = 3 ∧
        endOfSide (cornerCell (sideCorner i).1 (sideCorner i).2).1 = i) := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- The corner before an arc that leaves to the right. -/
theorem cornerCell_side : ∀ (q : Path) (j i : ZMod 4),
    pathEdge q j = Sum.inr (Sum.inr i) →
      (i = 1 ∧ IsOuterCell (cornerCell q j)) ∨
        (i ≠ 1 ∧ ¬IsOuterCell (cornerCell q j) ∧ (cornerCell q j).2 = 3 ∧
          endOfSide (cornerCell q j).1 = i - 1) := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- An outer cell next to a marked one is marked. -/
theorem cornerCell_top_outer : ∀ (q : Path) (j i : ZMod 4),
    pathEdge q j = Sum.inr (Sum.inl i) →
      (IsOuterCell (cornerCell q j) ↔ i = 1) ∧ (i ≠ 1 → (cornerCell q j).2 ≠ 3) := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- Different corners at the right come in at different ends. -/
theorem sideTarget_injective : Function.Injective sideTarget := by
  set_option synthInstance.maxSize 1000 in decide +kernel

end FloerTheory.DiagonalPiece
