import Canon.CombinatorialMap.PlaquetteSystem
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic

/-!
# The two hexagon pairs dual to a tetrahedron

The coupon of a tetrahedron with vertices `0, 1, 2, 3` is split by an inner edge into a lower
vertex (`false`), with two legs coming in, and an upper vertex (`true`), with two legs going out.
For a positive tetrahedron the faces `3, 1` come in and the faces `2, 0` go out; for a negative
one the faces `2, 0` come in and `3, 1` go out. The six edges of the tetrahedron, each named by
the pair of the faces on it, are drawn on the double of the two hexagons: five stay on the
bottom sheet, and the one on the faces `0, 3` crosses at a corner between the legs to the top
sheet, where it runs above the inner edge.

The darts at either vertex are numbered `0` (the inner edge), `1`, `2` counterclockwise. All
properties of these tables are checked by evaluation.
-/

namespace LatticeConjectures.DualCellulation

/-- Whether the face `j` of a tetrahedron goes out: its induced orientation is positive. -/
def isOut (pos : Bool) (j : Fin 4) : Bool :=
  pos == decide (j.val % 2 = 0)

/-- The face crossed by the leg `k ≠ 0` at the upper (`s = true`) or lower vertex. -/
def legFace (pos s : Bool) (k : Fin 3) : Fin 4 :=
  bif pos then (bif s then ![0, 0, 2] k else ![0, 3, 1] k)
  else (bif s then ![0, 1, 3] k else ![0, 2, 0] k)

/-- The leg across the face `j`. -/
def faceLeg (pos : Bool) (j : Fin 4) : Bool × Fin 3 :=
  (isOut pos j, bif pos then ![1, 2, 2, 1] j else ![2, 1, 1, 2] j)

/-- The six darts at the two vertices: the two ends of the inner edge, the tail marked `true`,
and one leg for each face. -/
def localEquiv (pos : Bool) : Bool × Fin 3 ≃ Bool ⊕ Fin 4 where
  toFun a := if a.2 = 0 then .inl !a.1 else .inr (legFace pos a.1 a.2)
  invFun := Sum.elim (fun b => (!b, 0)) (faceLeg pos)
  left_inv := by revert pos; decide
  right_inv := by revert pos; decide

/-- The number of points on a side of a hexagon: three on the middle of every edge below and one
on the middle of the inner edge above; one on the corner after the first leg. -/
def sideCount (k : Fin 3) (c top : Bool) : ℕ :=
  bif c then (if k = 1 then 1 else 0) else bif top then (if k = 0 then 1 else 0) else 3

/-- The points on the hexagons at one vertex, as seen from it. -/
abbrev LocalPoint : Type :=
  Σ k : Fin 3, Σ c : Bool, Σ top : Bool, Fin (sideCount k c top)

/-- The twelve points at a vertex in a list: the ten lower ones, counterclockwise, then two. -/
def pointTable : Fin 12 → LocalPoint :=
  ![⟨0, false, false, ⟨0, by decide⟩⟩, ⟨0, false, false, ⟨1, by decide⟩⟩,
    ⟨0, false, false, ⟨2, by decide⟩⟩, ⟨1, false, false, ⟨0, by decide⟩⟩,
    ⟨1, false, false, ⟨1, by decide⟩⟩, ⟨1, false, false, ⟨2, by decide⟩⟩,
    ⟨1, true, false, ⟨0, by decide⟩⟩, ⟨2, false, false, ⟨0, by decide⟩⟩,
    ⟨2, false, false, ⟨1, by decide⟩⟩, ⟨2, false, false, ⟨2, by decide⟩⟩,
    ⟨0, false, true, ⟨0, by decide⟩⟩, ⟨1, true, true, ⟨0, by decide⟩⟩]

/-- The number of a point in the table. -/
def pointNumber : LocalPoint → Fin 12
  | ⟨k, true, top, _⟩ => if top then (if k = 1 then 11 else 0) else 6
  | ⟨k, false, top, i⟩ =>
    if top then 10 else Fin.ofNat 12 (![0, 3, 7] k + i.val)

/-- The chords as a table on the numbers of the points. -/
def chordTable (pos : Bool) : Fin 12 → Fin 12 :=
  bif pos then ![9, 8, 3, 2, 7, 6, 5, 4, 1, 0, 11, 10]
  else ![9, 4, 3, 2, 1, 8, 7, 6, 5, 0, 11, 10]

/-- The chords in the hexagons at one vertex. They are the same at both vertices. -/
def localChord (pos : Bool) : Equiv.Perm LocalPoint where
  toFun x := pointTable (chordTable pos (pointNumber x))
  invFun x := pointTable (chordTable pos (pointNumber x))
  left_inv := by revert pos; decide
  right_inv := by revert pos; decide

/-- An unordered pair of indices in increasing order. -/
def sortPair (a b : Fin 4) : Fin 4 × Fin 4 :=
  (min a b, max a b)

/-- The edge of the tetrahedron, as a pair of faces, of a point: on a leg across the face `j`
the faces `j` and, in the order of the leg, the others; on the inner edge below the pairs
`{i, i + 1}`, above and on the corners `{0, 3}`. -/
def facePair (pos s : Bool) : LocalPoint → Fin 4 × Fin 4
  | ⟨_, true, _, _⟩ => (0, 3)
  | ⟨k, false, top, i⟩ =>
    if k = 0 then
      if top then (0, 3)
      else
        let r : ℕ := if s then 2 - i.val else i.val
        (Fin.ofNat 4 r, Fin.ofNat 4 (r + 1))
    else
      let r : ℕ := if s then i.val else 2 - i.val
      sortPair (legFace pos s k) ((legFace pos s k).succAbove (Fin.ofNat 3 r))

/-- The order of the points of a hexagon counterclockwise from a point. -/
def localArc (x y : LocalPoint) : ℕ ×ₗ (Bool ×ₗ ℕ) :=
  toLex
    ((if x.1 = y.1 then
        if toLex (y.2.1, (y.2.2.2 : ℕ)) < toLex (x.2.1, (x.2.2.2 : ℕ)) then 3 else 0
      else if x.1 + 1 = y.1 then 1 else 2),
    toLex (y.2.1, (y.2.2.2 : ℕ)))

/-- The chords are a fixed point free involution. -/
theorem localChord_localChord : ∀ pos x, localChord pos (localChord pos x) = x ∧
    localChord pos x ≠ x := by
  decide

/-- A chord stays in its sheet. -/
theorem localChord_sheet : ∀ pos x, (localChord pos x).2.2.1 = x.2.2.1 := by
  decide

set_option synthInstance.maxSize 2000 in
/-- The chords do not cross. -/
theorem localChord_noncrossing : ∀ pos x z, z.2.2.1 = x.2.2.1 → z ≠ x →
    localArc x z < localArc x (localChord pos x) →
      localArc x (localChord pos z) < localArc x (localChord pos x) := by
  decide +kernel

/-- From a corner the chord goes to the middle of an edge. -/
theorem localChord_side : ∀ pos (x : LocalPoint), x.2.1 = true →
    (localChord pos x).2.1 = false := by
  decide

/-- A chord joins points of one edge of the tetrahedron. -/
theorem facePair_localChord : ∀ pos s x, facePair pos s (localChord pos x) = facePair pos s x := by
  decide

/-- The pairs are increasing. -/
theorem facePair_lt : ∀ pos s x, (facePair pos s x).1 < (facePair pos s x).2 := by
  decide

set_option synthInstance.maxSize 2000 in
/-- The points on one side of a vertex, in both sheets, lie on different edges. -/
theorem facePair_injective : ∀ pos s (x y : LocalPoint), x.2.1 = false → y.2.1 = false →
    x.1 = y.1 → facePair pos s x = facePair pos s y → x = y := by
  decide

/-- Across the middle of the inner edge the order of the points is reversed. -/
theorem facePair_inner : ∀ pos s top (i : Fin (sideCount 0 false top)),
    facePair pos (!s) ⟨0, false, top, i.rev⟩ = facePair pos s ⟨0, false, top, i⟩ := by
  decide

/-- The two sides of a corner carry one edge. -/
theorem facePair_corner : ∀ pos s k top (i : Fin (sideCount k true top)),
    facePair pos s ⟨k, true, !top, i⟩ = facePair pos s ⟨k, true, top, i⟩ := by
  decide

/-- A leg belongs to a face whose induced sign tells its vertex. -/
theorem isOut_legFace : ∀ pos s k, k ≠ 0 → isOut pos (legFace pos s k) = s := by
  decide

/-- The two indices off a pair, in order. -/
theorem exists_offPair : ∀ a b : Fin 4, a < b → ∃ c d : Fin 4, c < d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧
    d ≠ b ∧ ∀ k, (c = k ∨ d = k) ↔ (a ≠ k ∧ b ≠ k) := by
  decide

/-- Both vertices have an edge coming in and an edge going out. -/
theorem exists_tail_and_head : ∀ pos s,
    (∃ k, (localEquiv pos (s, k)).elim id (isOut pos) = true) ∧
      ∃ k, (localEquiv pos (s, k)).elim id (isOut pos) = false := by
  decide

end LatticeConjectures.DualCellulation
