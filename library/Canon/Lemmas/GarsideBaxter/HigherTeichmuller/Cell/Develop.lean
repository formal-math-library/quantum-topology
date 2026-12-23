/-
The polygon of flags of a point of the coordinate space and the pairings of its sides.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Crossing
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Monodromy
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Pattern
import Mathlib.Data.Fin.SuccPred

/-!
# Developing the polygon

Each face has the standard flags of its vertex functions and each side the gluing element of its
edge functions.  Carried to the chart of the face `0` along the diagonals, the flags form a polygon
whose opposite sides are paired by elements of `PGL_m(ℝ)`.

## Main definitions and statements

* `GarsideBaxter.HigherTeichmuller.cellTriple`, `cellCrossing`: a face and a side.
* `GarsideBaxter.HigherTeichmuller.vertexFlag`, `vertexMove`: the polygon and its pairings.
* `GarsideBaxter.HigherTeichmuller.devFlag_eq_vertexFlag`: the faces fit together.
* `GarsideBaxter.HigherTeichmuller.vertexMove_smul`: a pairing carries a side to the opposite one.
-/

open FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ} (x : CellCoord r m)

/-- The standard flags of a face. -/
def cellTriple (t : CellFace r) : Fin 3 → Flag ℝ m :=
  fun i => (tableFrames (isFullTable_extendTriples fun w => (faceValue_pos x t w).ne') i :
    Flag ℝ m)

/-- The flags of a face are in general position. -/
theorem isGenericTriple_cellTriple (t : CellFace r) : IsGenericTriple (cellTriple x t) :=
  (isGenericFrames_iff _).1 (isGenericFrames_tableFrames _)

/-- The vertex functions of a face are the given values. -/
theorem vertexCoordinate_cellTriple (t : CellFace r) (w : TripleIndex m) :
    vertexCoordinate (cellTriple x t) w.1 = faceValue x t w :=
  vertexCoordinate_tableFrames (fun a => (faceValue_pos x t a).ne') w

/-- The gluing element of a side, from the chart of its face to that of the glued one. -/
def cellCrossing (q : CellFace r × Fin 3) : PGL(m, ℝ) :=
  crossingElement (sideTriple (cellTriple x) q) (sideTriple (cellTriple x) (mateSide q))
    (sideValue x q)

/-- The gluing element of the other side is the inverse. -/
theorem cellCrossing_mateSide (q : CellFace r × Fin 3) :
    cellCrossing x (mateSide q) = (cellCrossing x q)⁻¹ := by
  rw [cellCrossing, cellCrossing, mateSide_mateSide,
    ← crossingElement_reverse _ _ fun a _ _ => (sideValue_pos x q a).ne']
  congr 1
  exact funext (sideValue_mateSide x q)

/-- The gluing element carries a side to its mate, reversed. -/
theorem cellCrossing_smul (hm : 0 < m) (q : CellFace r × Fin 3) :
    cellCrossing x q • cellTriple x q.1 q.2 = cellTriple x (mateSide q).1 ((mateSide q).2 + 1) ∧
      cellCrossing x q • cellTriple x q.1 (q.2 + 1) =
        cellTriple x (mateSide q).1 (mateSide q).2 := by
  obtain ⟨h0, h1, -⟩ := crossingElement_spec ((isGenericTriple_cellTriple x q.1).rotate q.2)
    ((isGenericTriple_cellTriple x (mateSide q).1).rotate (mateSide q).2) hm
    fun a _ _ => (sideValue_pos x q a).ne'
  simpa [cellCrossing, sideTriple] using And.intro h0 h1

/-- From the chart of the face `0` to that of a face, along the diagonals. -/
def develop : CellFace r → PGL(m, ℝ) :=
  Fin.induction 1 fun t A => cellCrossing x (t.castSucc, 2) * A

/-- The chart of the face `0` is the reference. -/
theorem develop_zero : develop x 0 = 1 :=
  rfl

/-- The next chart, across a diagonal. -/
theorem develop_succ (t : Fin (4 * r + 3)) :
    develop x t.succ = cellCrossing x (t.castSucc, 2) * develop x t.castSucc :=
  rfl

/-- The flag at a corner in the chart of the face `0`. -/
def devFlag (q : CellFace r × Fin 3) : Flag ℝ m :=
  (develop x q.1)⁻¹ • cellTriple x q.1 q.2

/-- The element of a side, in the chart of the face `0`. -/
def sideMove (q : CellFace r × Fin 3) : PGL(m, ℝ) :=
  (develop x (mateSide q).1)⁻¹ * cellCrossing x q * develop x q.1

/-- The element of the other side is the inverse. -/
theorem sideMove_mateSide (q : CellFace r × Fin 3) :
    sideMove x (mateSide q) = (sideMove x q)⁻¹ := by
  rw [sideMove, sideMove, mateSide_mateSide, cellCrossing_mateSide]
  group

/-- The element of a side carries its flags to those of its mate, reversed. -/
theorem sideMove_smul (hm : 0 < m) (q : CellFace r × Fin 3) :
    sideMove x q • devFlag x q = devFlag x ((mateSide q).1, (mateSide q).2 + 1) ∧
      sideMove x q • devFlag x (q.1, q.2 + 1) = devFlag x (mateSide q) := by
  obtain ⟨h0, h1⟩ := cellCrossing_smul x hm q
  simp only [sideMove, devFlag, mul_smul, smul_inv_smul, h0, h1, and_self]

/-- The two sides of a diagonal. -/
theorem mateSide_diagonal (t : Fin (4 * r + 3)) :
    mateSide (r := r) (t.castSucc, 2) = (t.succ, 0) := by
  have h : (t : ℕ) ≠ 4 * r + 3 := by omega
  simp [mateSide, sideEdge, h, edgeSide]
  rfl

/-- The diagonals are the identity in the chart of the face `0`. -/
theorem sideMove_diagonal (t : Fin (4 * r + 3)) : sideMove x (t.castSucc, 2) = 1 := by
  rw [sideMove, mateSide_diagonal, develop_succ]
  group

/-- The side of the polygon from the vertex `j` to the next one. -/
def polygonSide (j : Fin (4 * r + 6)) : CellFace r × Fin 3 :=
  if h : (j : ℕ) < 2 * r + 3 then edgeSide (.inr ⟨j, h⟩, false)
  else edgeSide (.inr ⟨j - (2 * r + 3), by omega⟩, true)

/-- The vertices of the three corners of a face. -/
theorem cornerVertex_mk (t : CellFace r) :
    cornerVertex (t, 0) = 0 ∧ cornerVertex (t, 1) = (t : ℕ) + 1 ∧
      cornerVertex (t, 2) = (t : ℕ) + 2 :=
  ⟨rfl, rfl, rfl⟩

/-- The three kinds of sides of the polygon. -/
theorem polygonSide_eq (j : Fin (4 * r + 6)) :
    ((j : ℕ) = 0 ∧ polygonSide j = (0, 0)) ∨
      (∃ t : CellFace r, (t : ℕ) + 1 = j ∧ polygonSide j = (t, 1)) ∨
      ((j : ℕ) = 4 * r + 5 ∧ polygonSide j = (Fin.last (4 * r + 3), 2)) := by
  have := j.isLt
  unfold polygonSide
  split_ifs with h <;> simp only [edgeSide] <;> split_ifs with h'
  · exact .inl ⟨h', rfl⟩
  · exact .inr (.inl ⟨_, Nat.sub_add_cancel (Nat.pos_of_ne_zero h'), rfl⟩)
  · exact .inr (.inr ⟨by omega, rfl⟩)
  · exact .inr (.inl ⟨_, show (j : ℕ) - (2 * r + 3) + (2 * r + 2) + 1 = j by omega, rfl⟩)

/-- The side at a vertex starts there. -/
theorem cornerVertex_polygonSide (j : Fin (4 * r + 6)) : cornerVertex (polygonSide j) = j := by
  rcases polygonSide_eq j with ⟨h, e⟩ | ⟨t, h, e⟩ | ⟨h, e⟩ <;>
    simp only [e, cornerVertex_mk, Fin.val_last] <;> omega

/-- The side at a vertex ends at the next one. -/
theorem cornerVertex_polygonSide_add_one (j : Fin (4 * r + 6)) :
    cornerVertex ((polygonSide j).1, (polygonSide j).2 + 1) = (j + 1 : Fin (4 * r + 6)) := by
  have := j.isLt
  rw [Fin.val_add_one]
  rcases polygonSide_eq j with ⟨h, e⟩ | ⟨t, h, e⟩ | ⟨h, e⟩
  · rw [if_neg fun hl => by simp [hl] at h, e]
    show cornerVertex ((0 : CellFace r), (1 : Fin 3)) = _
    rw [(cornerVertex_mk _).2.1, h]
    rfl
  · rw [if_neg fun hl => by simp [hl] at h; omega, e]
    show cornerVertex (t, (2 : Fin 3)) = _
    rw [(cornerVertex_mk _).2.2]
    omega
  · rw [if_pos (Fin.ext h), e]
    rfl

/-- The number of a vertex is less than the number of vertices. -/
theorem cornerVertex_lt (q : CellFace r × Fin 3) : cornerVertex q < 4 * r + 6 := by
  have := q.1.isLt
  unfold cornerVertex
  split_ifs <;> omega

/-- A side of the polygon is not a diagonal. -/
theorem isLeft_polygonSide (j : Fin (4 * r + 6)) :
    (sideEdge (polygonSide j)).1.isLeft = false := by
  unfold polygonSide
  split_ifs <;> rw [sideEdge_edgeSide] <;> rfl

/-- A side that is not a diagonal is a side of the polygon. -/
theorem exists_polygonSide_eq {q : CellFace r × Fin 3} (h : ¬ (sideEdge q).1.isLeft = true) :
    ∃ j, polygonSide j = q := by
  rcases hq : sideEdge q with ⟨d | i, b⟩
  · exact absurd (by rw [hq]; rfl) h
  have hq' : edgeSide (.inr i, b) = q := by rw [← hq, edgeSide_sideEdge]
  have := i.isLt
  cases b
  · refine ⟨⟨i, by omega⟩, ?_⟩
    rw [polygonSide, dif_pos (show (i : ℕ) < 2 * r + 3 from i.isLt), ← hq']
  · refine ⟨⟨i + (2 * r + 3), by omega⟩, ?_⟩
    rw [polygonSide, dif_neg (show ¬ (i : ℕ) + (2 * r + 3) < 2 * r + 3 by omega), ← hq']
    simp only [Nat.add_sub_cancel]

/-- A side of the polygon is glued to the opposite one. -/
theorem mateSide_polygonSide (j : Fin (4 * r + 6)) :
    mateSide (polygonSide j) = polygonSide (j + ⟨2 * r + 3, by omega⟩) := by
  have := j.isLt
  by_cases h : (j : ℕ) < 2 * r + 3
  · have e : ((j + ⟨2 * r + 3, by omega⟩ : Fin (4 * r + 6)) : ℕ) = j + (2 * r + 3) := by
      rw [Fin.val_add, Nat.mod_eq_of_lt (by simp; omega)]
    rw [polygonSide, polygonSide, dif_pos h, dif_neg (by omega), mateSide, sideEdge_edgeSide]
    simp only [e, Nat.add_sub_cancel]
    rfl
  · have e : ((j + ⟨2 * r + 3, by omega⟩ : Fin (4 * r + 6)) : ℕ) = j - (2 * r + 3) := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod (by simp; omega), Nat.mod_eq_of_lt (by simp; omega)]
      simp only
      omega
    rw [polygonSide, polygonSide, dif_neg h, dif_pos (by omega), mateSide, sideEdge_edgeSide]
    simp only [e]
    rfl

/-- The flags of the polygon. -/
def vertexFlag (j : Fin (4 * r + 6)) : Flag ℝ m :=
  devFlag x (polygonSide j)

/-- The element that carries the side at the vertex `j` to the opposite one. -/
def vertexMove (j : Fin (4 * r + 6)) : PGL(m, ℝ) :=
  sideMove x (polygonSide j)

/-- The pairing of the opposite side is the inverse. -/
theorem vertexMove_opposite (j : Fin (4 * r + 6)) :
    vertexMove x (j + ⟨2 * r + 3, by omega⟩) = (vertexMove x j)⁻¹ := by
  rw [vertexMove, ← mateSide_polygonSide, sideMove_mateSide]
  rfl

/-- The first corner of every face is the vertex `0`. -/
theorem devFlag_zero (hm : 0 < m) (t : CellFace r) :
    devFlag x (t, 0) = devFlag x (0, 0) := by
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih =>
    have h := (sideMove_smul x hm (t.castSucc, 2)).2
    rw [sideMove_diagonal, one_smul, mateSide_diagonal] at h
    exact h.symm.trans ih

/-- **The faces fit together**: the flag at a corner depends on its vertex alone. -/
theorem devFlag_eq_vertexFlag (hm : 0 < m) (q : CellFace r × Fin 3) {j : Fin (4 * r + 6)}
    (hj : cornerVertex q = j) : devFlag x q = vertexFlag x j := by
  obtain ⟨t, k⟩ := q
  have hjlt := j.isLt
  have htlt := t.isLt
  fin_cases k
  · have hj0 : j = 0 := Fin.ext (by simpa [cornerVertex] using hj.symm)
    subst hj0
    exact devFlag_zero x hm t
  · show devFlag x (t, (1 : Fin 3)) = _
    have hj' : (t : ℕ) + 1 = j := hj
    rcases polygonSide_eq j with ⟨h, e⟩ | ⟨t', h, e⟩ | ⟨h, e⟩
    · omega
    · rw [vertexFlag, e, Fin.ext (show (t : ℕ) = t' by omega)]
    · omega
  · show devFlag x (t, (2 : Fin 3)) = _
    have hj' : (t : ℕ) + 2 = j := hj
    rcases polygonSide_eq j with ⟨h, e⟩ | ⟨t', h, e⟩ | ⟨h, e⟩
    · omega
    · have htlt' := t'.isLt
      obtain ⟨s, rfl⟩ : ∃ s : Fin (4 * r + 3), s.castSucc = t := ⟨⟨t, by omega⟩, rfl⟩
      obtain rfl : t' = s.succ := Fin.ext
        (by simp only [Fin.val_succ]; simp only [Fin.val_castSucc] at hj'; omega)
      have h' := (sideMove_smul x hm (s.castSucc, 2)).1
      rw [sideMove_diagonal, one_smul, mateSide_diagonal] at h'
      rw [vertexFlag, e]
      exact h'
    · rw [vertexFlag, e, Fin.ext (show (t : ℕ) = (Fin.last (4 * r + 3) : CellFace r) by
        simp only [Fin.val_last]; omega)]

/-- **A pairing carries the side at `j` to the opposite side, reversed.** -/
theorem vertexMove_smul (hm : 0 < m) (j : Fin (4 * r + 6)) :
    vertexMove x j • vertexFlag x j = vertexFlag x (j + ⟨2 * r + 3, by omega⟩ + 1) ∧
      vertexMove x j • vertexFlag x (j + 1) = vertexFlag x (j + ⟨2 * r + 3, by omega⟩) := by
  obtain ⟨h0, h1⟩ := sideMove_smul x hm (polygonSide j)
  rw [mateSide_polygonSide] at h0 h1
  refine ⟨?_, ?_⟩
  · rw [vertexFlag, vertexMove, h0]
    exact devFlag_eq_vertexFlag x hm _ (cornerVertex_polygonSide_add_one _)
  · rw [← devFlag_eq_vertexFlag x hm ((polygonSide j).1, (polygonSide j).2 + 1)
      (cornerVertex_polygonSide_add_one j), vertexMove, h1]
    rfl

end GarsideBaxter.HigherTeichmuller
