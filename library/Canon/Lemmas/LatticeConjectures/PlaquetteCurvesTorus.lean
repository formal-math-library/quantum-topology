/-
The three-torus made of one cube.
-/
import Canon.Lemmas.LatticeConjectures.PlaquetteCurvesExamples

/-!
# The three-torus made of one cube

The cubic lattice with opposite faces of one cube glued has one vertex with six legs, three edges,
three squares and one cube. The vertex is resolved into a tree of four trivalent vertices: a
middle one, and three that carry two legs each. The six legs go round the tree in the order
`+x, +y, +z, -x, -y, -z`. In this order the link of the lattice vertex, an octahedron, has the
triangle of the three odd legs in the upper sheet, that of the three even legs in the lower
sheet, and the six sides between successive legs cross from sheet to sheet at a corner.

## Main definitions

* `LatticeConjectures.CubeTorus.tree`: the resolved one-skeleton, with four vertices and six
  edges.
* `LatticeConjectures.CubeTorus.squares`: the boundaries of the three squares.

## Main results

* `LatticeConjectures.CubeTorus.isCellulation_squares`: they are a cellulation, with one cube.
* `LatticeConjectures.CubeTorus.squares_not_regular`: the boundary of a square passes an edge
  twice.
-/

namespace LatticeConjectures.CubeTorus

open CombinatorialMapB

/-- The resolved one-skeleton: the darts `0`, `1`, `2` are at the middle vertex, and at the
vertex `k + 1` are two legs `3 k + 3`, `3 k + 4` and the branch `3 k + 5` to the middle. The
edges `3`, `4`, `5` are those of the lattice. -/
def tree : CombinatorialMapB (Fin 12) (Fin 4) (Fin 6) (Fin 2) :=
  ofTables ⟨![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9], ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10],
      by decide, by decide⟩
    ⟨![5, 8, 11, 7, 9, 0, 10, 3, 1, 4, 6, 2], ![5, 8, 11, 7, 9, 0, 10, 3, 1, 4, 6, 2],
      by decide, by decide⟩
    ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3] ![0, 1, 2, 3, 5, 0, 4, 3, 1, 5, 4, 2]
    ![0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0] 12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Two points in each sheet on an edge of the lattice; on a branch of the tree two above and
four below. -/
abbrev mid (e : Fin 6) (top : Bool) : ℕ := if e < 3 then bif top then 2 else 4 else 2

/-- One point on each of the six corners at which the sides between successive legs cross from
sheet to sheet. -/
abbrev corner : Fin 12 → ℕ := ![0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0]

/-- The chords at a vertex with two legs, by the place of the dart, `0` and `1` for the legs and
`2` for the branch: the place, side and number of the other end of the chord at a point. -/
def legTable : Fin 3 → Bool → Bool → ℕ → Fin 3 × Bool × ℕ
  | 0, false, true, i => (2, false, 1 - i)
  | 0, true, true, _ => (1, false, 0)
  | 1, false, true, 0 => (0, true, 0)
  | 1, false, true, _ => (1, true, 0)
  | 1, true, true, _ => (1, false, 1)
  | 2, _, true, i => (0, false, 1 - i)
  | 0, false, false, 0 => (2, false, 3)
  | 0, false, false, _ => (0, true, 0)
  | 0, true, false, _ => (0, false, 1)
  | 1, false, false, i => (2, false, 2 - i)
  | 1, true, false, _ => (2, false, 0)
  | 2, _, false, 0 => (1, true, 0)
  | 2, _, false, 1 => (1, false, 1)
  | 2, _, false, 2 => (1, false, 0)
  | 2, _, false, _ => (0, false, 0)

/-- The other end of the chord at a point: at the middle vertex the second half of the points of
each branch goes to the first half of those of the next. -/
def partnerIndex (d : Fin 12) (c top : Bool) (i : ℕ) : Fin 12 × Bool × ℕ :=
  if (d : ℕ) < 3 then
    let n := mid (tree.edge d) top
    (if n / 2 ≤ i then tree.rot d else tree.rot.symm d, false, n - 1 - i)
  else
    let t := legTable ⟨(d : ℕ) % 3, Nat.mod_lt _ (by omega)⟩ c top i
    ((Fin.ofNat 12 ((d : ℕ) / 3 * 3 + (t.1 : ℕ))), t.2)

/-- The other end of each chord is a point of its side. -/
theorem partnerIndex_lt : ∀ x : tree.SidePoint mid corner,
    (partnerIndex x.1 x.2.1 x.2.2.1 x.2.2.2).2.2 <
      tree.sidePoints mid corner (partnerIndex x.1 x.2.1 x.2.2.1 x.2.2.2).1
        (partnerIndex x.1 x.2.1 x.2.2.1 x.2.2.2).2.1 x.2.2.1 := by
  decide +kernel

/-- The chord at a point. -/
def partner (x : tree.SidePoint mid corner) : tree.SidePoint mid corner :=
  ⟨(partnerIndex x.1 x.2.1 x.2.2.1 x.2.2.2).1, (partnerIndex x.1 x.2.1 x.2.2.1 x.2.2.2).2.1,
    x.2.2.1, ⟨_, partnerIndex_lt x⟩⟩

/-- The squares in the planes `xy`, `xz` and `yz` start on the upper sheet of a leg. -/
abbrev startDart : Fin 3 → Fin 12 := ![3, 3, 6]

/-- The numbers of the points at which the squares start. -/
abbrev startIndex : Fin 3 → ℕ := ![0, 1, 1]

/-- The boundaries of the three squares of the cubic lattice with one cube. -/
def squares : PlaquetteCurves tree (Fin 3) where
  trivalent := by decide +kernel
  mid := mid
  corner := corner
  chord := ⟨partner, partner, by decide +kernel, by decide +kernel⟩
  start p := ⟨startDart p, false, true, ⟨startIndex p, by revert p; decide +kernel⟩⟩
  chord_chord := by decide +kernel
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet := by decide +kernel
  noncrossing := by decide +kernel
  start_mid := by decide +kernel
  cover := cover_of_periodic _ _ 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Distances of the gaps from one of them, in the order of `rankOf`. -/
abbrev rank : Fin 12 → List (List ℕ) :=
  ![[[0, 11, 11, 18, 16], [3, 9, 15], [17], [16]], [[17, 17, 12, 5, 16], [16, 8, 14], [16], [15]],
    [[17, 6, 12, 12, 1], [15, 9, 3], [1], [2]], [[2, 9, 15], [4, 11, 14], [14, 8], [13, 7]],
    [[9, 9, 20], [6, 12, 18], [20, 14], [19, 13]], [[15, 19, 10, 10, 1], [14, 10, 4], [2], [3]],
    [[15, 15, 9], [17, 6, 12], [10, 16], [11, 16]], [[16, 10, 3], [15, 12, 5], [4, 14], [5, 13]],
    [[15, 4, 11, 16, 16], [13, 7, 17], [16], [17]], [[19, 8, 8], [17, 11, 5], [7, 9], [6, 10]],
    [[8, 14, 14], [11, 5, 16], [14, 3], [15, 4]], [[2, 13, 13, 7, 18], [4, 10, 16], [18], [17]]]

set_option synthInstance.maxSize 2000 in
/-- One cube is left beside the three squares. -/
theorem natCard_pieces : Nat.card (Quot squares.AreAdjacent) = 1 :=
  natCard_pieces_eq_one squares ⟨0, false, false, 0⟩
    (fun g => rankOf rank g.1 g.2.1 g.2.2.1 g.2.2.2) (by decide +kernel)

/-- The sheet in which every leg is left at once for another leg. -/
abbrev passageSheet (d : Fin 12) : Bool := decide ((d : ℕ) % 3 = 2)

/-- The three squares cellulate the three-torus with one cube: `4 - 6 + 3 - 1 = 0`. -/
theorem isCellulation_squares : squares.IsCellulation := by
  refine ⟨fun d => ⟨⟨d, false, passageSheet d, ⟨0, by revert d; decide +kernel⟩⟩, 0, rfl, rfl,
    fun k hk => absurd hk (Nat.not_lt_zero k), by revert d; decide +kernel⟩, ?_⟩
  rw [natCard_pieces]
  simp

/-- The cells are not embedded: the boundary of a square passes an edge of the lattice twice. -/
theorem squares_not_regular :
    ∃ p m n, let x := squares.next^[m] (squares.start p)
      let y := squares.next^[n] (squares.start p)
      x.2.1 = false ∧ y.2.1 = false ∧ tree.edge x.1 = tree.edge y.1 ∧ x ≠ y :=
  ⟨0, 0, 5, by decide +kernel⟩

end LatticeConjectures.CubeTorus
