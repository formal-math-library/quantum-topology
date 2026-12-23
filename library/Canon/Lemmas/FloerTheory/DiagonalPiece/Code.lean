/-
The code of a bordered diagram, reflected and capped by the diagonal piece.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Cells
import Canon.Lemmas.BorderedFloer.CodeGluing.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Reflecting a code and capping it with the diagonal piece

The roles of the α- and the β-curves of a bordered code are exchanged and its surface is
reflected, so that the end `j` becomes the end `1 - j` and the corner `j` the corner `-j`.  Its
arcs into the extra point then are rows, and the diagonal piece takes them to four columns at a
new extra point, which gets the number of the old one: the end `-k` of the old extra point
continues in the row `k` and the column `l` ends in the end `-l` of the new one.  The result is a
bordered code of one genus more, whose crossings are the old ones and the eight of the piece.

## Main definitions

* `FloerTheory.DiagonalPiece.oldPoint`, `FloerTheory.DiagonalPiece.newPoint`: the crossings.
* `FloerTheory.DiagonalPiece.edge`, `FloerTheory.DiagonalPiece.low`, `FloerTheory.DiagonalPiece.up`,
  `FloerTheory.DiagonalPiece.marked`: the code.
-/

namespace FloerTheory.DiagonalPiece

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CurveClassification

variable {m g : ℕ}

/-- The eight crossings of the piece numbered. -/
def pathIndex : Path ≃ Fin 8 where
  toFun q := if q.1 = (0, 0) then 0 else if q.1 = (1, 1) then 1 else if q.1 = (0, 1) then 2
    else if q.1 = (1, 2) then 3 else if q.1 = (2, 3) then 4 else if q.1 = (0, 2) then 5
    else if q.1 = (1, 3) then 6 else 7
  invFun := ![⟨(0, 0), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩,
    ⟨(2, 3), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(0, 3), by decide⟩]
  left_inv := by decide
  right_inv := by decide

/-- The crossings of the new code. -/
def point : Fin m ⊕ Path ≃ Fin (m + 8) :=
  ((Equiv.refl _).sumCongr pathIndex).trans finSumFinEquiv

/-- A crossing of the old code, the old extra point standing for the new one. -/
def oldPoint (p : Fin m) : Fin (m + 8) :=
  point (Sum.inl p)

/-- A crossing of the piece. -/
def newPoint (q : Path) : Fin (m + 8) :=
  point (Sum.inr q)

/-- An end of the old code in the new one; an end at the old extra point is the first end of the
row that it continues in. -/
def reflectEnd (p₀ : Fin m) (t : Fin m × ZMod 4) : Fin (m + 8) × ZMod 4 :=
  if t.1 = p₀ then (newPoint (sideTarget t.2).1, (sideTarget t.2).2)
  else (oldPoint t.1, 1 - t.2)

/-- The arcs. -/
def edge (p₀ : Fin m) (edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4) (d : Fin (m + 8) × ZMod 4) :
    Fin (m + 8) × ZMod 4 :=
  Sum.elim
    (fun p => if p = p₀ then (newPoint (topTarget d.2).1, (topTarget d.2).2)
      else reflectEnd p₀ (edge₀ (p, 1 - d.2)))
    (fun q => Sum.elim (fun t => (newPoint t.1, t.2))
      (Sum.elim (fun i => (oldPoint p₀, i)) fun i => reflectEnd p₀ (edge₀ (p₀, i)))
      (pathEdge q d.2))
    (point.symm d.1)

/-- The loop of a side: the first for the sides `0` and `2`. -/
def loopOfSide (k : Fin 4) : Fin 2 :=
  if k = 0 ∨ k = 2 then 0 else 1

/-- The α-curve through a crossing: an old β-circle, or the loop of the column. -/
def low (up₀ : Fin m → Fin (g + 1)) (z : Fin (m + 8)) : Fin (g + 1) ⊕ Fin 2 :=
  Sum.elim (fun p => Sum.inl (up₀ p)) (fun q => Sum.inr (loopOfSide q.1.2)) (point.symm z)

/-- The β-circles: the old α-circles and the two rows continued by the old loops. -/
def circleIndex : Fin g ⊕ Fin 2 ≃ Fin (g + 1 + 1) :=
  finSumFinEquiv

/-- The β-circle through a crossing: that of the old α-curve, or that of the row. -/
def up (low₀ : Fin m → Fin g ⊕ Fin 2) (z : Fin (m + 8)) : Fin (g + 1 + 1) :=
  circleIndex (Sum.elim low₀ (fun q => Sum.inr (loopOfSide q.1.1)) (point.symm z))

/-- A cell of the piece lies in the region of the base point: it is cut by the diagonal, it is
the corner, or it continues into a marked corner at the old extra point. -/
def IsMarkedCell (p₀ : Fin m) (P₀ : Finset (Fin m × ZMod 4)) (c : Fin 4 × Fin 4) : Prop :=
  IsOuterCell c ∨ c.2 = 3 ∧ (p₀, endOfSide c.1) ∈ P₀

instance (p₀ : Fin m) (P₀ : Finset (Fin m × ZMod 4)) (c : Fin 4 × Fin 4) :
    Decidable (IsMarkedCell p₀ P₀ c) := by
  unfold IsMarkedCell
  infer_instance

/-- The corners in the region of the base point. -/
def marked (p₀ : Fin m) (P₀ : Finset (Fin m × ZMod 4)) : Finset (Fin (m + 8) × ZMod 4) :=
  Finset.univ.filter fun d =>
    Sum.elim (fun p => decide (if p = p₀ then d.2 = 0 else (p, -d.2) ∈ P₀))
      (fun q => decide (IsMarkedCell p₀ P₀ (cornerCell q d.2))) (point.symm d.1) = true

variable {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}

/-- The arc from an end at the new extra point. -/
theorem edge_extra (j : ZMod 4) :
    edge p₀ edge₀ (oldPoint p₀, j) = (newPoint (topTarget j).1, (topTarget j).2) := by
  simp [edge, oldPoint]

/-- The arc from an end at an old crossing. -/
theorem edge_old {p : Fin m} (hp : p ≠ p₀) (j : ZMod 4) :
    edge p₀ edge₀ (oldPoint p, j) = reflectEnd p₀ (edge₀ (p, 1 - j)) := by
  simp [edge, oldPoint, hp]

/-- An arc inside the piece. -/
theorem edge_inner {q : Path} {j : ZMod 4} {t : Path × ZMod 4}
    (h : pathEdge q j = Sum.inl t) : edge p₀ edge₀ (newPoint q, j) = (newPoint t.1, t.2) := by
  simp [edge, newPoint, h]

/-- An arc to the new extra point. -/
theorem edge_top {q : Path} {j i : ZMod 4} (h : pathEdge q j = Sum.inr (Sum.inl i)) :
    edge p₀ edge₀ (newPoint q, j) = (oldPoint p₀, i) := by
  simp [edge, newPoint, h]

/-- An arc that leaves the piece to the right. -/
theorem edge_side {q : Path} {j i : ZMod 4} (h : pathEdge q j = Sum.inr (Sum.inr i)) :
    edge p₀ edge₀ (newPoint q, j) = reflectEnd p₀ (edge₀ (p₀, i)) := by
  simp [edge, newPoint, h]

/-- The first end of a continued row. -/
theorem reflectEnd_point (i : ZMod 4) :
    reflectEnd p₀ (p₀, i) = (newPoint (sideTarget i).1, (sideTarget i).2) :=
  if_pos rfl

/-- A reflected end away from the old extra point. -/
theorem reflectEnd_old {p : Fin m} (hp : p ≠ p₀) (k : ZMod 4) :
    reflectEnd p₀ (p, k) = (oldPoint p, 1 - k) :=
  if_neg hp

/-- The marked corners at the new extra point. -/
theorem mem_marked_extra (j : ZMod 4) : (oldPoint p₀, j) ∈ marked p₀ P₀ ↔ j = 0 := by
  simp [marked, oldPoint]

/-- The marked corners at an old crossing. -/
theorem mem_marked_old {p : Fin m} (hp : p ≠ p₀) (j : ZMod 4) :
    (oldPoint p, j) ∈ marked p₀ P₀ ↔ (p, -j) ∈ P₀ := by
  simp [marked, oldPoint, hp]

/-- The marked corners in the piece. -/
theorem mem_marked_new (q : Path) (j : ZMod 4) :
    (newPoint q, j) ∈ marked p₀ P₀ ↔ IsMarkedCell p₀ P₀ (cornerCell q j) := by
  simp [marked, newPoint]

/-- Every crossing is an old one or one of the piece. -/
theorem point_cases (z : Fin (m + 8)) :
    (∃ p, z = oldPoint p) ∨ ∃ q, z = newPoint q := by
  obtain ⟨p | q, rfl⟩ := point.surjective z
  exacts [Or.inl ⟨p, rfl⟩, Or.inr ⟨q, rfl⟩]

/-- Different crossings have different numbers. -/
theorem oldPoint_injective : Function.Injective (oldPoint : Fin m → Fin (m + 8)) :=
  fun _ _ h => Sum.inl_injective (point.injective h)

/-- Different crossings of the piece have different numbers. -/
theorem newPoint_injective : Function.Injective (newPoint : Path → Fin (m + 8)) :=
  fun _ _ h => Sum.inr_injective (point.injective h)

/-- The old crossings are none of the piece. -/
theorem oldPoint_ne_newPoint (p : Fin m) (q : Path) : oldPoint p ≠ newPoint q :=
  fun h => Sum.inl_ne_inr (point.injective h)

end FloerTheory.DiagonalPiece
