/-
The gluing pattern of a closed surface cut along a curve and its coordinates.
-/
import Canon.Lemmas.FockGoncharov.Atlas.TripleNormalForm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Pi

/-!
# The polygon of a closed surface cut along a curve

Throughout, the genus is `r + 2`.  The surface cut along a non-separating curve is a polygon with
`4 r + 6` vertices, numbered from `0`, whose opposite sides are glued; the vertices of one parity
go to one of the two punctures.  It is triangulated by the diagonals from the vertex `0`: the face
`t` has the vertices `0, t + 1, t + 2`.  The side `(t, k)` of a face runs from its corner `k` to its
corner `k + 1`.

The coordinates are logarithms: one number for each positive triple of weights in each face, and
`m - 1` for each of the `6 r + 6` edges.

## Main definitions

* `GarsideBaxter.HigherTeichmuller.sideEquiv`: the two sides of every edge;
  `GarsideBaxter.HigherTeichmuller.mateSide`: the other side.
* `GarsideBaxter.HigherTeichmuller.sideLog`, `sideValue`, `faceValue`: the values of coordinates.
* `GarsideBaxter.HigherTeichmuller.gapForm`: the gaps of the monodromy at a puncture.
* `GarsideBaxter.HigherTeichmuller.IsGapPoint`: the two monodromies can be glued.
-/

open FockGoncharov

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ}

/-- The faces of the polygon. -/
abbrev CellFace (r : ℕ) : Type :=
  Fin (4 * r + 4)

/-- The edges: the diagonals and the pairs of opposite sides. -/
abbrev CellEdge (r : ℕ) : Type :=
  Fin (4 * r + 3) ⊕ Fin (2 * r + 3)

/-- The number of the vertex at a corner. -/
def cornerVertex (q : CellFace r × Fin 3) : ℕ :=
  if q.2 = 0 then 0 else if q.2 = 1 then q.1 + 1 else q.1 + 2

/-- The edge of a side, with `true` for the second of its two sides. -/
def sideEdge (q : CellFace r × Fin 3) : CellEdge r × Bool :=
  if q.2 = 0 then
    if h : (q.1 : ℕ) = 0 then (.inr 0, false) else (.inl ⟨q.1 - 1, by omega⟩, false)
  else if q.2 = 1 then
    if h : (q.1 : ℕ) + 1 < 2 * r + 3 then (.inr ⟨q.1 + 1, h⟩, false)
    else (.inr ⟨q.1 + 1 - (2 * r + 3), by omega⟩, true)
  else
    if h : (q.1 : ℕ) = 4 * r + 3 then (.inr (Fin.last _), true)
    else (.inl ⟨q.1, by omega⟩, true)

/-- The side at an end of an edge. -/
def edgeSide : CellEdge r × Bool → CellFace r × Fin 3
  | (.inl d, false) => (⟨d + 1, by omega⟩, 0)
  | (.inl d, true) => (⟨d, by omega⟩, 2)
  | (.inr j, false) => if (j : ℕ) = 0 then (0, 0) else (⟨j - 1, by omega⟩, 1)
  | (.inr j, true) =>
      if h : (j : ℕ) = 2 * r + 2 then (Fin.last _, 2) else (⟨j + (2 * r + 2), by omega⟩, 1)

/-- A side is recovered from its edge and end. -/
theorem edgeSide_sideEdge (q : CellFace r × Fin 3) : edgeSide (sideEdge q) = q := by
  obtain ⟨t, k⟩ := q
  have ht := t.isLt
  unfold sideEdge
  fin_cases k
  all_goals simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  · split_ifs with h
    · rw [edgeSide, if_pos (by rfl)]
      exact Prod.ext (Fin.ext h.symm) rfl
    · rw [edgeSide]
      exact Prod.ext (Fin.ext (show (t : ℕ) - 1 + 1 = t by omega)) rfl
  · split_ifs with h
    · rw [edgeSide, if_neg (show (t : ℕ) + 1 ≠ 0 by omega)]
      exact Prod.ext (Fin.ext (show (t : ℕ) + 1 - 1 = t by omega)) rfl
    · rw [edgeSide, dif_neg (show (t : ℕ) + 1 - (2 * r + 3) ≠ 2 * r + 2 by omega)]
      exact Prod.ext (Fin.ext (show (t : ℕ) + 1 - (2 * r + 3) + (2 * r + 2) = t by omega)) rfl
  · split_ifs with h
    · rw [edgeSide,
        dif_pos (show ((Fin.last (2 * r + 2) : Fin (2 * r + 3)) : ℕ) = 2 * r + 2 from rfl)]
      exact Prod.ext (Fin.ext (show 4 * r + 3 = t by omega)) rfl
    · rw [edgeSide]

/-- An end of an edge is recovered from its side. -/
theorem sideEdge_edgeSide (p : CellEdge r × Bool) : sideEdge (edgeSide p) = p := by
  rcases p with ⟨d | j, _ | _⟩
  · rw [edgeSide, sideEdge, if_pos rfl, dif_neg (show (d : ℕ) + 1 ≠ 0 by omega)]
    rfl
  · have := d.isLt
    rw [edgeSide, sideEdge, if_neg (show (2 : Fin 3) ≠ 0 by decide),
      if_neg (show (2 : Fin 3) ≠ 1 by decide),
      dif_neg (show (d : ℕ) ≠ 4 * r + 3 by omega)]
  · rw [edgeSide]
    split_ifs with h
    · rw [sideEdge, if_pos rfl, dif_pos (by rfl)]
      exact Prod.ext (congrArg Sum.inr (Fin.ext h.symm)) rfl
    · have := j.isLt
      rw [sideEdge, if_neg (show (1 : Fin 3) ≠ 0 by decide), if_pos rfl,
        dif_pos (show (j : ℕ) - 1 + 1 < 2 * r + 3 by omega)]
      exact Prod.ext (congrArg Sum.inr (Fin.ext (show (j : ℕ) - 1 + 1 = j by omega))) rfl
  · rw [edgeSide]
    split_ifs with h
    · rw [sideEdge, if_neg (show (2 : Fin 3) ≠ 0 by decide),
        if_neg (show (2 : Fin 3) ≠ 1 by decide),
        dif_pos (show ((Fin.last (4 * r + 3) : CellFace r) : ℕ) = 4 * r + 3 from rfl)]
      exact Prod.ext (congrArg Sum.inr (Fin.ext h.symm)) rfl
    · have := j.isLt
      rw [sideEdge, if_neg (show (1 : Fin 3) ≠ 0 by decide), if_pos rfl,
        dif_neg (show ¬ (j : ℕ) + (2 * r + 2) + 1 < 2 * r + 3 by omega)]
      exact Prod.ext (congrArg Sum.inr (Fin.ext
        (show (j : ℕ) + (2 * r + 2) + 1 - (2 * r + 3) = j by omega))) rfl

/-- Every side is one end of one edge. -/
def sideEquiv (r : ℕ) : CellFace r × Fin 3 ≃ CellEdge r × Bool :=
  ⟨sideEdge, edgeSide, edgeSide_sideEdge, sideEdge_edgeSide⟩

/-- The other side of the same edge. -/
def mateSide (q : CellFace r × Fin 3) : CellFace r × Fin 3 :=
  edgeSide ((sideEdge q).1, !(sideEdge q).2)

/-- The other side has the same edge and the other end. -/
theorem sideEdge_mateSide (q : CellFace r × Fin 3) :
    sideEdge (mateSide q) = ((sideEdge q).1, !(sideEdge q).2) :=
  sideEdge_edgeSide _

/-- The other side of the other side. -/
theorem mateSide_mateSide (q : CellFace r × Fin 3) : mateSide (mateSide q) = q := by
  simp [mateSide, sideEdge_edgeSide, edgeSide_sideEdge]

/-- The index of the coordinates: triples of weights in the faces, points of the edges. -/
abbrev CellIndex (r m : ℕ) : Type :=
  (CellFace r × TripleIndex m) ⊕ (CellEdge r × Fin (m - 1))

/-- The logarithms of the coordinates. -/
abbrev CellCoord (r m : ℕ) : Type :=
  CellIndex r m → ℝ

/-- The logarithm of the edge function of a side at the weight `a` of its first corner. -/
def sideLog (q : CellFace r × Fin 3) (a : ℕ) : CellCoord r m →ₗ[ℝ] ℝ :=
  if h : 0 < a ∧ a < m then
    LinearMap.proj (R := ℝ) (φ := fun _ : CellIndex r m => ℝ)
      (.inr ((sideEdge q).1,
        if (sideEdge q).2 then ⟨m - a - 1, by omega⟩ else ⟨a - 1, by omega⟩))
  else 0

/-- The edge functions of a side. -/
def sideValue (x : CellCoord r m) (q : CellFace r × Fin 3) (a : ℕ) : ℝ :=
  Real.exp (sideLog q a x)

/-- The vertex functions of a face. -/
def faceValue (x : CellCoord r m) (f : CellFace r) (w : TripleIndex m) : ℝ :=
  Real.exp (x (.inl (f, w)))

/-- The corners at the vertices of parity `p`. -/
def cornersOfParity (r p : ℕ) : Finset (CellFace r × Fin 3) :=
  Finset.univ.filter fun q => cornerVertex q % 2 = p

/-- The gaps of the monodromy at the puncture of parity `p`: the logarithms of the edge functions
next to it and of the levels of the vertex functions at its corners. -/
def gapForm (p : ℕ) (k : Fin (m - 1)) : CellCoord r m →ₗ[ℝ] ℝ :=
  ∑ q ∈ cornersOfParity r p, (sideLog q (k + 1) +
    ∑ w ∈ Finset.univ.filter (fun w : TripleIndex m => w.1 q.2 = (k : ℕ) + 1),
      LinearMap.proj (R := ℝ) (φ := fun _ : CellIndex r m => ℝ) (.inl (q.1, w)))

/-- The monodromies at the two punctures can be glued: the gaps of the first are those of the
inverse of the second, and they are positive. -/
def IsGapPoint (x : CellCoord r m) : Prop :=
  ∀ k : Fin (m - 1), gapForm 0 k x = gapForm 1 k.rev x ∧ 0 < gapForm 0 k x

/-- The parameters of the cell: coordinates with glued monodromies, and the twist. -/
abbrev CellParam (r m : ℕ) : Type :=
  {x : CellCoord r m // IsGapPoint x} × (Fin (m - 1) → ℝ)

/-- The edge functions of the other side are reversed. -/
theorem sideLog_mateSide (q : CellFace r × Fin 3) (a : ℕ) :
    (sideLog (mateSide q) a : CellCoord r m →ₗ[ℝ] ℝ) = sideLog q (m - a) := by
  by_cases h : 0 < a ∧ a < m
  · rw [sideLog, sideLog, dif_pos h, dif_pos ⟨by omega, by omega⟩]
    rcases hq : sideEdge q with ⟨e, b⟩
    cases b <;> simp [sideEdge_mateSide, hq]
    all_goals (congr; omega)
  · rw [sideLog, sideLog, dif_neg h, dif_neg (by omega)]

/-- The values of the other side are reversed. -/
theorem sideValue_mateSide (x : CellCoord r m) (q : CellFace r × Fin 3) (a : ℕ) :
    sideValue x (mateSide q) a = sideValue x q (m - a) := by
  rw [sideValue, sideValue, sideLog_mateSide]

/-- Edge functions are positive. -/
theorem sideValue_pos (x : CellCoord r m) (q : CellFace r × Fin 3) (a : ℕ) :
    0 < sideValue x q a :=
  Real.exp_pos _

/-- Vertex functions are positive. -/
theorem faceValue_pos (x : CellCoord r m) (f : CellFace r) (w : TripleIndex m) :
    0 < faceValue x f w :=
  Real.exp_pos _

end GarsideBaxter.HigherTeichmuller
