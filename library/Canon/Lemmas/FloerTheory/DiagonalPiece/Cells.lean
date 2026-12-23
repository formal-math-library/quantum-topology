/-
The piece with a diagonal that exchanges the α- and the β-arcs of the torus: crossings and cells.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Free

/-!
# The diagonal piece

The diagram that exchanges the two kinds of arcs of a bordered diagram with torus boundary is
drawn in a triangle whose diagonal carries two bands.  Four columns, α-arcs, come down from the
top and four rows, β-arcs, come in from the right; the column `l` and the row `k` meet once for
`k < l`, and on the diagonal the column and the row of a place turn into those two places further,
so that the crossings are the eight basis elements of the torus algebra.  At a crossing the end
`0` points to the top, the end `1` to the right.

The cells are named by the row below and the column to the left of them, so the cell `(i, j)`
lies between the rows `i - 1` and `i` and the columns `j` and `j + 1`.  Those cut by the diagonal
and the one in the corner belong to the region of the base point.

## Main definitions

* `FloerTheory.DiagonalPiece.pointAt`: the crossing at a place.
* `FloerTheory.DiagonalPiece.pathEdge`: where the arc from an end leads.
* `FloerTheory.DiagonalPiece.cornerCell`: the cell of a corner.

## Main statements

* `FloerTheory.DiagonalPiece.pathEdge_inner`, `FloerTheory.DiagonalPiece.pathEdge_top`,
  `FloerTheory.DiagonalPiece.pathEdge_side`: an arc has two ends.
-/

namespace FloerTheory.DiagonalPiece

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CurveTwist
  BorderedFloer.CurveClassification

/-- The number of a side with a given end at an extra point: the end `-k` belongs to the side
`k`. -/
def sideOf (j : ZMod 4) : Fin 4 :=
  (-j : ZMod 4)

/-- The end at an extra point with the number of a side. -/
def endOfSide (k : Fin 4) : ZMod 4 :=
  -(k.val : ZMod 4)

/-- The crossing at the place `(k, l)` for `k ≤ l`: for `k = l` the turning crossing of that
place. -/
def pointAt (k l : Fin 4) : Path :=
  if h : k < l then ⟨(k, l), Or.inl h⟩
  else if k = 0 ∨ k = 2 then ⟨(0, 0), by decide⟩ else ⟨(1, 1), by decide⟩

/-- The end to the top at the place `(k, l)`. -/
def topEnd (k l : Fin 4) : ZMod 4 :=
  if k < l ∨ k < 2 then 0 else 2

/-- The end to the right at the place `(k, l)`. -/
def rightEnd (k l : Fin 4) : ZMod 4 :=
  topEnd k l + 1

/-- The place of a crossing that has a given end: at a turning crossing the ends `2` and `3`
belong to the place two further. -/
def placeOf (q : Path) (j : ZMod 4) : Fin 4 × Fin 4 :=
  if q.1.1 = q.1.2 ∧ (j = 2 ∨ j = 3) then (q.1.1 + 2, q.1.2 + 2) else q.1

/-- Where the arc from an end of a crossing of the piece leads: to an end of such a crossing, to
an end at the top extra point, or to an end at the extra point on the right. -/
def pathEdge (q : Path) (j : ZMod 4) : (Path × ZMod 4) ⊕ (ZMod 4 ⊕ ZMod 4) :=
  let k := (placeOf q j).1
  let l := (placeOf q j).2
  if j = topEnd k l then
    if k = 0 then Sum.inr (Sum.inl (endOfSide l))
    else Sum.inl (pointAt (k - 1) l, 2)
  else if j = rightEnd k l then
    if l = 3 then Sum.inr (Sum.inr (endOfSide k))
    else Sum.inl (pointAt k (l + 1), 3)
  else if j = 2 then Sum.inl (pointAt (k + 1) l, topEnd (k + 1) l)
  else Sum.inl (pointAt k (l - 1), rightEnd k (l - 1))

/-- Where the arc from an end at the top extra point leads. -/
def topTarget (j : ZMod 4) : Path × ZMod 4 :=
  (pointAt 0 (sideOf j), topEnd 0 (sideOf j))

/-- Where the arc from an end at the right extra point leads. -/
def sideTarget (j : ZMod 4) : Path × ZMod 4 :=
  (pointAt (sideOf j) 3, rightEnd (sideOf j) 3)

/-- The cell of a corner; the two corners of a turning crossing against the diagonal get a cell
cut by it. -/
def cornerCell (q : Path) (j : ZMod 4) : Fin 4 × Fin 4 :=
  let k := q.1.1
  let l := q.1.2
  if k = l then
    if j = 0 then (k, k) else if j = 2 then (k + 2, k + 2) else (3, 0)
  else if j = 0 then (k, l)
  else if j = 1 then (k + 1, l)
  else if j = 2 then (k + 1, l - 1)
  else (k, l - 1)

/-- The cell is part of the region of the base point. -/
def IsOuterCell (c : Fin 4 × Fin 4) : Prop :=
  c.2 < c.1 ∨ c.1 = 0 ∧ c.2 = 3

instance (c : Fin 4 × Fin 4) : Decidable (IsOuterCell c) := by
  unfold IsOuterCell
  infer_instance

/-- An arc between two crossings of the piece has two ends. -/
theorem pathEdge_inner : ∀ s t : Path × ZMod 4,
    pathEdge s.1 s.2 = Sum.inl t → pathEdge t.1 t.2 = Sum.inl s ∧ t ≠ s := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- An arc to the top extra point has two ends. -/
theorem pathEdge_top : ∀ (q : Path) (j i : ZMod 4),
    pathEdge q j = Sum.inr (Sum.inl i) ↔ topTarget i = (q, j) := by
  decide +kernel

/-- An arc to the right extra point has two ends. -/
theorem pathEdge_side : ∀ (q : Path) (j i : ZMod 4),
    pathEdge q j = Sum.inr (Sum.inr i) ↔ sideTarget i = (q, j) := by
  decide +kernel

/-- Between crossings of the piece a column goes to a column of the same loop and a row to a row
of the same loop. -/
theorem pathEdge_inner_kind : ∀ s t : Path × ZMod 4,
    pathEdge s.1 s.2 = Sum.inl t →
      if s.2 = 0 ∨ s.2 = 2 then (t.2 = 0 ∨ t.2 = 2) ∧ t.1.stop = s.1.stop
      else ¬(t.2 = 0 ∨ t.2 = 2) ∧ t.1.start = s.1.start := by
  decide +kernel

/-- The columns reach the top extra point. -/
theorem topTarget_kind : ∀ i : ZMod 4,
    ((topTarget i).2 = 0 ∨ (topTarget i).2 = 2) ∧
      (topTarget i).1.stop = sideIdem (sideOf i) := by
  decide +kernel

/-- The rows reach the extra point on the right. -/
theorem sideTarget_kind : ∀ i : ZMod 4,
    ¬((sideTarget i).2 = 0 ∨ (sideTarget i).2 = 2) ∧
      (sideTarget i).1.start = sideIdem (sideOf i) := by
  decide +kernel

/-- The next corner inside the piece lies in the same cell. -/
theorem cornerCell_next : ∀ (q : Path) (j : ZMod 4) (t : Path × ZMod 4),
    pathEdge q j = Sum.inl t →
      cornerCell t.1 (t.2 - 1) = cornerCell q j ∨
        IsOuterCell (cornerCell t.1 (t.2 - 1)) ∧ IsOuterCell (cornerCell q j) := by
  decide +kernel

end FloerTheory.DiagonalPiece
