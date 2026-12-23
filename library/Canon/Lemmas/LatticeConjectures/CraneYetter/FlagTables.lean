/-
The flags at the two vertices dual to a tetrahedron.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraphTables

/-!
# The flags at the two vertices dual to a tetrahedron

A flag at a vertex of the cellulation dual to glued tetrahedra is a point on the middle of a leg
with a side. Its two-cell is the edge of the tetrahedron of the point, its edge the inner edge or
a face, and its three-cell one of the two ends of that edge of the tetrahedron, given by a table.
The changes of edge, two-cell and three-cell of the cellulation are tables as well, and each
changes its own entry alone.

## Main definitions

* `LatticeConjectures.DualCellulation.flagCorner`: the three-cell of a flag.
* `LatticeConjectures.DualCellulation.localChange`: the changes of a flag at one vertex.
* `LatticeConjectures.DualCellulation.flagFace`: the edge of a flag.
* `LatticeConjectures.DualCellulation.flagSupport`, `flagPair`: the vertices of its edge and of
  its two-cell.
* `LatticeConjectures.DualCellulation.localMove`: the changes within one tetrahedron.
* `LatticeConjectures.DualCellulation.LocalAgree`: flags with the same entries in a set.
-/

namespace LatticeConjectures.DualCellulation

/-- A point on the middle of a leg of one vertex with a side. -/
abbrev LocalFlag : Type :=
  {x : LocalPoint // x.2.1 = false} × Bool

/-- The three-cell of a flag at the lower vertex, by the number of its point and its side. -/
def cornerTable (pos : Bool) : Bool → Fin 12 → Fin 4
  | false => bif pos then ![2, 3, 0, 1, 0, 2, 0, 2, 0, 3, 2, 0]
      else ![2, 3, 0, 1, 0, 3, 0, 2, 1, 3, 2, 0]
  | true => bif pos then ![3, 0, 1, 0, 2, 1, 0, 0, 3, 2, 1, 0]
      else ![3, 0, 1, 0, 3, 1, 0, 1, 3, 2, 1, 0]

/-- The three-cell of a flag: a vertex of the tetrahedron. At the upper vertex the table is
reversed. -/
def flagCorner (pos s : Bool) (f : LocalFlag) : Fin 4 :=
  bif s then (cornerTable pos f.2 (pointNumber f.1.1)).rev
  else cornerTable pos f.2 (pointNumber f.1.1)

/-- The edge of a flag: the inner edge, or the face that the leg crosses. -/
def flagFace (pos s : Bool) (f : LocalFlag) : Option (Fin 4) :=
  if f.1.1.1 = 0 then none else some (legFace pos s f.1.1.1)

/-- The step along a chord from a corner. -/
def localCornerStep (pos : Bool) : LocalPoint × Bool → LocalPoint × Bool
  | (⟨k, true, top, i⟩, b) => (localChord pos ⟨k, true, !top, i⟩, !b)
  | y => y

/-- One step from a corner reaches the middle of a leg. -/
theorem localCornerStep_side : ∀ pos (y : LocalPoint × Bool),
    (localCornerStep pos y).1.2.1 = false := by
  decide

/-- The change of the edge of a flag. -/
def localOtherEdge (pos : Bool) (f : LocalFlag) : LocalFlag :=
  (⟨_, localCornerStep_side pos (localChord pos f.1.1, !f.2)⟩,
    (localCornerStep pos (localChord pos f.1.1, !f.2)).2)

/-- The change of the two-cell of a flag. -/
def localOtherCell : LocalFlag → LocalFlag
  | (⟨⟨k, false, top, i⟩, _⟩, true) =>
    if h : (i : ℕ) + 1 < sideCount k false top then (⟨⟨k, false, top, ⟨i + 1, h⟩⟩, rfl⟩, false)
    else if h' : 0 < sideCount k false (!top) then
      (⟨⟨k, false, !top, ⟨sideCount k false (!top) - 1, Nat.sub_lt h' Nat.one_pos⟩⟩, rfl⟩, true)
    else (⟨⟨k, false, top, ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩⟩, rfl⟩, false)
  | (⟨⟨k, false, top, i⟩, _⟩, false) =>
    if 0 < (i : ℕ) then
      (⟨⟨k, false, top, ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩⟩, rfl⟩, true)
    else if h' : 0 < sideCount k false (!top) then (⟨⟨k, false, !top, ⟨0, h'⟩⟩, rfl⟩, false)
    else
      (⟨⟨k, false, top, ⟨sideCount k false top - 1,
        Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.one_pos⟩⟩, rfl⟩, true)
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- The changes of edge, two-cell and three-cell of a flag at one vertex. -/
def localChange (pos : Bool) : Fin 3 → LocalFlag → LocalFlag :=
  ![localOtherEdge pos, localOtherCell, fun f => (f.1, !f.2)]

/-- Across the inner edge: the point seen from the other end, with the other side. -/
def localOtherEnd : LocalFlag → LocalFlag
  | (⟨⟨k, false, top, i⟩, _⟩, b) => (⟨⟨k, false, top, i.rev⟩, rfl⟩, !b)
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- The vertices of the tetrahedron in the simplex dual to the edge of a flag. -/
def flagSupport (pos s : Bool) (f : LocalFlag) : Finset (Fin 4) :=
  (flagFace pos s f).elim Finset.univ Finset.univ.erase

/-- The vertices of the edge of the tetrahedron dual to the two-cell of a flag. -/
def flagPair (pos s : Bool) (f : LocalFlag) : Finset (Fin 4) :=
  (Finset.univ.erase (facePair pos s f.1.1).1).erase (facePair pos s f.1.1).2

/-- The changes within one tetrahedron: across the inner edge, and at either vertex. -/
def localMove (pos : Bool) (i : Fin 4) (p : Bool × LocalFlag) : Bool × LocalFlag :=
  (Fin.cases (if p.2.1.1.1 = 0 then (!p.1, localOtherEnd p.2) else p)
    (fun k => (p.1, localChange pos k p.2)) i)

/-- Two flags of one tetrahedron agree in the entries of `S`. -/
def LocalAgree (pos : Bool) (S : Set (Fin 4)) (p q : Bool × LocalFlag) : Prop :=
  (0 ∈ S → p.1 = q.1) ∧ (1 ∈ S → flagSupport pos p.1 p.2 = flagSupport pos q.1 q.2) ∧
    (2 ∈ S → flagPair pos p.1 p.2 = flagPair pos q.1 q.2) ∧
    (3 ∈ S → flagCorner pos p.1 p.2 = flagCorner pos q.1 q.2)

/-- The face of a leg is one of the faces on the edge of each point on it. -/
theorem flagFace_mem : ∀ pos s (f : LocalFlag), ∀ j, flagFace pos s f = some j →
    isOut pos j = s ∧ (j = (facePair pos s f.1.1).1 ∨ j = (facePair pos s f.1.1).2) := by
  decide

set_option synthInstance.maxSize 2000 in
/-- A flag at a vertex is determined by its edge, two-cell and three-cell. -/
theorem flag_ext : ∀ pos s (f g : LocalFlag), flagFace pos s f = flagFace pos s g →
    facePair pos s f.1.1 = facePair pos s g.1.1 → flagCorner pos s f = flagCorner pos s g →
    f = g := by
  decide +kernel

/-- The change of edge keeps two-cell and three-cell. -/
theorem localOtherEdge_spec : ∀ pos s (f : LocalFlag),
    flagFace pos s (localOtherEdge pos f) ≠ flagFace pos s f ∧
      facePair pos s (localOtherEdge pos f).1.1 = facePair pos s f.1.1 ∧
      flagCorner pos s (localOtherEdge pos f) = flagCorner pos s f := by
  decide

/-- The change of two-cell keeps edge and three-cell. -/
theorem localOtherCell_spec : ∀ pos s (f : LocalFlag),
    flagFace pos s (localOtherCell f) = flagFace pos s f ∧
      facePair pos s (localOtherCell f).1.1 ≠ facePair pos s f.1.1 ∧
      flagCorner pos s (localOtherCell f) = flagCorner pos s f := by
  decide

/-- Across the inner edge the three entries are kept. -/
theorem localOtherEnd_spec : ∀ pos s (f : LocalFlag), f.1.1.1 = 0 →
    (localOtherEnd f).1.1.1 = 0 ∧
      facePair pos (!s) (localOtherEnd f).1.1 = facePair pos s f.1.1 ∧
      flagCorner pos (!s) (localOtherEnd f) = flagCorner pos s f := by
  decide

/-- Across a triangle the three-cell is the same vertex of the triangle: it depends only on the
place of the point on the leg and its side, as seen from the tetrahedron that it leaves. -/
theorem flagCorner_across : ∀ pos pos' s (f g : LocalFlag), f.1.1.1 ≠ 0 → g.1.1.1 ≠ 0 →
    (g.1.1.2.2.2 : ℕ) = 2 - (f.1.1.2.2.2 : ℕ) → g.2 = !f.2 → ∀ r : Fin 3,
      flagCorner pos s f = (legFace pos s f.1.1.1).succAbove r →
      flagCorner pos' (!s) g = (legFace pos' (!s) g.1.1.1).succAbove r := by
  decide +kernel

/-- The vertices of two-cell and three-cell lie on those of the edge, and there are two and one
of them. -/
theorem flagPair_subset : ∀ pos s (f : LocalFlag),
    flagPair pos s f ⊆ flagSupport pos s f ∧ (flagPair pos s f).card = 2 ∧
      flagCorner pos s f ∈ flagPair pos s f := by
  decide

/-- Across the inner edge the vertices of edge and two-cell are kept. -/
theorem flagSupport_otherEnd : ∀ pos s (f : LocalFlag), f.1.1.1 = 0 →
    flagSupport pos (!s) (localOtherEnd f) = flagSupport pos s f ∧
      flagPair pos (!s) (localOtherEnd f) = flagPair pos s f := by
  decide

set_option synthInstance.maxSize 2000 in
/-- Across a triangle the vertices of the two-cell are the same vertices of the triangle. -/
theorem flagPair_across : ∀ pos pos' s (f g : LocalFlag), f.1.1.1 ≠ 0 → g.1.1.1 ≠ 0 →
    (g.1.1.2.2.2 : ℕ) = 2 - (f.1.1.2.2.2 : ℕ) → ∀ r : Fin 3,
      ((legFace pos s f.1.1.1).succAbove r ∈ flagPair pos s f ↔
        (legFace pos' (!s) g.1.1.1).succAbove r ∈ flagPair pos' (!s) g) := by
  decide +kernel

end LatticeConjectures.DualCellulation
