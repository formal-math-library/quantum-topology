/-
Small families of plaquette curves, some of them passing an edge twice.
-/
import Canon.Lemmas.LatticeConjectures.PlaquetteCurves.OfSystem
import Canon.Lemmas.CombinatorialMap.DumbbellPlaquette

/-!
# Examples of plaquette curves

## Main definitions

* `LatticeConjectures.DumbbellCurves.bridge`: discs on the first loop of the dumbbell and on the
  curve round the outside of the plane dumbbell, which passes the bridge in both directions; one
  ball is left, a cellulation of the three-sphere that is not regular.
* `LatticeConjectures.DumbbellCurves.projective`: the same with the second curve running twice
  round the second loop, so that it is twice a generator of the first homology: a projective space.
* `LatticeConjectures.DumbbellCurves.finger`: discs on the two loops, the second pushed out along
  the bridge and back; the count equation holds and every edge is on a disc, but the link of the
  first vertex is not connected.
* `LatticeConjectures.DumbbellCurves.rimFinger`: the same with the detour pushed over the rim, so
  that the second curve turns back to the leg it came from in the other sheet.
* `LatticeConjectures.DumbbellCurves.outer`: a disc on the outside curve of `bridge` alone; every
  leg has a passage and one piece is left, so only the count equation fails.
* `LatticeConjectures.DumbbellCurves.lollipop`: discs on the two loops alone, which leave the
  bridge on no two-cell.

## Main results

* `LatticeConjectures.natCard_pieces_eq_one`: a falling rank of the gaps leaves a single piece.
* `LatticeConjectures.DumbbellCurves.natCard_pieces_bridge` and its namesakes for the other
  examples: one piece is left beside the discs.
-/

namespace LatticeConjectures

open CombinatorialMapB

variable {D V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F} {P : Type*}

/-- If a rank of the gaps falls, along adjacent gaps, towards `root`, a single piece is left when
the surface is cut along the curves. -/
theorem natCard_pieces_eq_one (L : PlaquetteCurves Γ P) (root : L.Gap) (rank : L.Gap → ℕ)
    (near : ∀ g, g = root ∨ rank (L.joinGap g) < rank g ∨
      (∃ d top, (g = ⟨d, false, top, Fin.last _⟩ ∧ rank ⟨d, true, top, 0⟩ < rank g) ∨
        (g = ⟨d, true, top, 0⟩ ∧ rank ⟨d, false, top, Fin.last _⟩ < rank g) ∨
        (g = ⟨d, true, top, Fin.last _⟩ ∧ rank ⟨Γ.rot d, false, top, 0⟩ < rank g) ∨
        (g = ⟨Γ.rot d, false, top, 0⟩ ∧ rank ⟨d, true, top, Fin.last _⟩ < rank g)) ∨
      ∃ x, (g = ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.succ⟩ ∧
          rank ⟨(L.chord x).1, (L.chord x).2.1, (L.chord x).2.2.1, (L.chord x).2.2.2.castSucc⟩ <
            rank g) ∨
        (g = ⟨(L.chord x).1, (L.chord x).2.1, (L.chord x).2.2.1, (L.chord x).2.2.2.castSucc⟩ ∧
          rank ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.succ⟩ < rank g)) :
    Nat.card (Quot L.AreAdjacent) = 1 := by
  have key : ∀ n g, rank g = n → Quot.mk L.AreAdjacent g = Quot.mk _ root := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g hg
      obtain ⟨h, hlt, hadj⟩ | rfl :
          (∃ h, rank h < rank g ∧ (L.AreAdjacent g h ∨ L.AreAdjacent h g)) ∨ g = root := by
        rcases near g with h | h | ⟨d, top, h | h | h | h⟩ | ⟨x, h | h⟩
        · exact Or.inr h
        · exact Or.inl ⟨_, h, Or.inl (Or.inl rfl)⟩
        · exact Or.inl ⟨_, h.2, Or.inl (Or.inr (Or.inl ⟨d, top, h.1, rfl⟩))⟩
        · exact Or.inl ⟨_, h.2, Or.inr (Or.inr (Or.inl ⟨d, top, rfl, h.1⟩))⟩
        · exact Or.inl ⟨_, h.2, Or.inl (Or.inr (Or.inr (Or.inl ⟨d, top, h.1, rfl⟩)))⟩
        · exact Or.inl ⟨_, h.2, Or.inr (Or.inr (Or.inr (Or.inl ⟨d, top, rfl, h.1⟩)))⟩
        · exact Or.inl ⟨_, h.2, Or.inl (Or.inr (Or.inr (Or.inr ⟨x, h.1, rfl⟩)))⟩
        · exact Or.inl ⟨_, h.2, Or.inr (Or.inr (Or.inr (Or.inr ⟨x, rfl, h.1⟩)))⟩
      · refine (hadj.elim Quot.sound fun e => (Quot.sound e).symm).trans ?_
        exact ih _ (hg ▸ hlt) h rfl
      · rfl
  have : Subsingleton (Quot L.AreAdjacent) :=
    ⟨fun a b => Quot.induction_on₂ a b fun x y => (key _ x rfl).trans (key _ y rfl).symm⟩
  have : Nonempty (Quot L.AreAdjacent) := ⟨Quot.mk _ root⟩
  exact Nat.card_unique

/-- An entry of a table of ranks: the four lists of a dart are its middle in the bottom and the
top sheet and the corner after it in the bottom and the top sheet. -/
def rankOf {n : ℕ} (t : Fin n → List (List ℕ)) (d : Fin n) (c top : Bool) (i : ℕ) : ℕ :=
  ((t d).getD ((bif c then 2 else 0) + bif top then 1 else 0) []).getD i 0

namespace DumbbellCurves

open Dumbbell

/-- The points of `bridge`: two on the first loop and on the bridge, one on the second loop, all
in the top sheet. -/
abbrev bridgeMid (e : Fin 3) (top : Bool) : ℕ := bif top then ![2, 2, 1] e else 0

/-- The points of `projective`: two on every edge, all in the top sheet. -/
abbrev projectiveMid (e : Fin 3) (top : Bool) : ℕ := bif top then ![2, 2, 2] e else 0

/-- The points of `finger`: one on each loop, two on the bridge, all in the top sheet. -/
abbrev fingerMid (e : Fin 3) (top : Bool) : ℕ := bif top then ![1, 2, 1] e else 0

/-- The points of `lollipop`: one on each loop. -/
abbrev lollipopMid (e : Fin 3) (top : Bool) : ℕ := bif top then ![1, 0, 1] e else 0

/-- The corners that the second curve of `projective` passes to change its sheet. -/
abbrev projectiveCorner : Fin 6 → ℕ := ![0, 0, 0, 0, 1, 1]

/-- The points of `rimFinger`. -/
abbrev rimMid (e : Fin 3) (top : Bool) : ℕ := bif top then 1 else ![0, 1, 0] e

/-- The corners at which the second curve of `rimFinger` changes its sheet. -/
abbrev rimCorner : Fin 6 → ℕ := ![0, 0, 1, 1, 0, 0]

/-- The first curve starts on the first loop and the second on the second loop. -/
abbrev startDart : Fin 2 → Fin 6 := ![0, 4]

/-- The numbers of the points at which the curves of `bridge` and `projective` start. -/
abbrev startIndex : Fin 2 → ℕ := ![1, 0]

/-- The point number `i` on a side of a hexagon for `bridge`. -/
abbrev bridgePoint (d : Fin 6) (c top : Bool) (i : ℕ)
    (h : i < dumbbell.sidePoints bridgeMid (fun _ => 0) d c top) :
    dumbbell.SidePoint bridgeMid (fun _ => 0) :=
  ⟨d, c, top, ⟨i, h⟩⟩

/-- The point number `i` on a side of a hexagon for `projective`. -/
abbrev projectivePoint (d : Fin 6) (c top : Bool) (i : ℕ)
    (h : i < dumbbell.sidePoints projectiveMid projectiveCorner d c top) :
    dumbbell.SidePoint projectiveMid projectiveCorner :=
  ⟨d, c, top, ⟨i, h⟩⟩

/-- The point number `i` on a side of a hexagon for `finger`. -/
abbrev fingerPoint (d : Fin 6) (c top : Bool) (i : ℕ)
    (h : i < dumbbell.sidePoints fingerMid (fun _ => 0) d c top) :
    dumbbell.SidePoint fingerMid (fun _ => 0) :=
  ⟨d, c, top, ⟨i, h⟩⟩

/-- The point number `i` on a side of a hexagon for `lollipop`. -/
abbrev lollipopPoint (d : Fin 6) (c top : Bool) (i : ℕ)
    (h : i < dumbbell.sidePoints lollipopMid (fun _ => 0) d c top) :
    dumbbell.SidePoint lollipopMid (fun _ => 0) :=
  ⟨d, c, top, ⟨i, h⟩⟩

/-- The point on a side of a hexagon for `rimFinger`. -/
abbrev rimPoint (d : Fin 6) (c top : Bool)
    (h : 0 < dumbbell.sidePoints rimMid rimCorner d c top) :
    dumbbell.SidePoint rimMid rimCorner :=
  ⟨d, c, top, ⟨0, h⟩⟩

/-- Discs on the first loop and on the curve round the outside of the plane dumbbell. -/
def bridge : PlaquetteCurves dumbbell (Fin 2) where
  trivalent := by decide +kernel
  mid := bridgeMid
  corner := fun _ => 0
  chord :=
    (((Equiv.swap (bridgePoint 0 false true 1 (by decide))
        (bridgePoint 1 false true 0 (by decide))).trans
      (Equiv.swap (bridgePoint 1 false true 1 (by decide))
        (bridgePoint 2 false true 0 (by decide)))).trans
    (Equiv.swap (bridgePoint 2 false true 1 (by decide))
        (bridgePoint 0 false true 0 (by decide)))).trans
    ((Equiv.swap (bridgePoint 3 false true 0 (by decide))
        (bridgePoint 5 false true 0 (by decide))).trans
      (Equiv.swap (bridgePoint 3 false true 1 (by decide))
        (bridgePoint 4 false true 0 (by decide))))
  start p := ⟨startDart p, false, true, ⟨startIndex p, by revert p; decide +kernel⟩⟩
  chord_chord := by decide +kernel
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet := by decide +kernel
  noncrossing := by decide +kernel
  start_mid := by decide +kernel
  cover := cover_of_periodic _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The same with the second curve running twice round the second loop, changing its sheet at
two corners. -/
def projective : PlaquetteCurves dumbbell (Fin 2) where
  trivalent := by decide +kernel
  mid := projectiveMid
  corner := projectiveCorner
  chord :=
    ((((Equiv.swap (projectivePoint 0 false true 1 (by decide))
        (projectivePoint 1 false true 0 (by decide))).trans
      (Equiv.swap (projectivePoint 1 false true 1 (by decide))
        (projectivePoint 2 false true 0 (by decide)))).trans
    (Equiv.swap (projectivePoint 2 false true 1 (by decide))
        (projectivePoint 0 false true 0 (by decide)))).trans
    ((Equiv.swap (projectivePoint 3 false true 0 (by decide))
        (projectivePoint 5 false true 0 (by decide))).trans
      (Equiv.swap (projectivePoint 3 false true 1 (by decide))
        (projectivePoint 4 false true 0 (by decide))))).trans
    ((Equiv.swap (projectivePoint 4 true false 0 (by decide))
        (projectivePoint 5 true false 0 (by decide))).trans
      ((Equiv.swap (projectivePoint 4 false true 1 (by decide))
        (projectivePoint 4 true true 0 (by decide))).trans
        (Equiv.swap (projectivePoint 5 false true 1 (by decide))
        (projectivePoint 5 true true 0 (by decide)))))
  start p := ⟨startDart p, false, true, ⟨startIndex p, by revert p; decide +kernel⟩⟩
  chord_chord := by decide +kernel
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet := by decide +kernel
  noncrossing := by decide +kernel
  start_mid := by decide +kernel
  cover := cover_of_periodic _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Discs on the two loops, the boundary of the second making a detour along the bridge. -/
def finger : PlaquetteCurves dumbbell (Fin 2) where
  trivalent := by decide +kernel
  mid := fingerMid
  corner := fun _ => 0
  chord :=
    ((Equiv.swap (fingerPoint 0 false true 0 (by decide))
        (fingerPoint 1 false true 0 (by decide))).trans
      (Equiv.swap (fingerPoint 2 false true 0 (by decide))
        (fingerPoint 2 false true 1 (by decide)))).trans
    ((Equiv.swap (fingerPoint 3 false true 0 (by decide))
        (fingerPoint 5 false true 0 (by decide))).trans
      (Equiv.swap (fingerPoint 3 false true 1 (by decide))
        (fingerPoint 4 false true 0 (by decide))))
  start p := ⟨startDart p, false, true, ⟨0, by revert p; decide +kernel⟩⟩
  chord_chord := by decide +kernel
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet := by decide +kernel
  noncrossing := by decide +kernel
  start_mid := by decide +kernel
  cover := cover_of_periodic _ _ 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `finger` with the detour pushed over the rim: it turns back from sheet to sheet. -/
def rimFinger : PlaquetteCurves dumbbell (Fin 2) where
  trivalent := by decide +kernel
  mid := rimMid
  corner := rimCorner
  chord :=
    (((Equiv.swap (rimPoint 0 false true (by decide)) (rimPoint 1 false true (by decide))).trans
      (Equiv.swap (rimPoint 2 false true (by decide)) (rimPoint 2 true true (by decide)))).trans
    (Equiv.swap (rimPoint 2 false false (by decide)) (rimPoint 2 true false (by decide)))).trans
    (((Equiv.swap (rimPoint 3 false true (by decide)) (rimPoint 5 false true (by decide))).trans
      (Equiv.swap (rimPoint 3 true true (by decide)) (rimPoint 4 false true (by decide)))).trans
    (Equiv.swap (rimPoint 3 false false (by decide)) (rimPoint 3 true false (by decide))))
  start p := ⟨startDart p, false, true, ⟨0, by revert p; decide +kernel⟩⟩
  chord_chord := by decide +kernel
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet := by decide +kernel
  noncrossing := by decide +kernel
  start_mid := by decide +kernel
  cover := cover_of_periodic _ _ 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option synthInstance.maxSize 2000 in
/-- A disc on the curve round the outside of the plane dumbbell alone. Its points are those of
`finger`. -/
def outer : PlaquetteCurves dumbbell (Fin 1) where
  trivalent := by decide +kernel
  mid := fingerMid
  corner := fun _ => 0
  chord :=
    ((Equiv.swap (fingerPoint 0 false true 0 (by decide))
        (fingerPoint 2 false true 1 (by decide))).trans
      (Equiv.swap (fingerPoint 1 false true 0 (by decide))
        (fingerPoint 2 false true 0 (by decide)))).trans
    ((Equiv.swap (fingerPoint 3 false true 0 (by decide))
        (fingerPoint 5 false true 0 (by decide))).trans
      (Equiv.swap (fingerPoint 3 false true 1 (by decide))
        (fingerPoint 4 false true 0 (by decide))))
  start _ := ⟨4, false, true, ⟨0, by decide +kernel⟩⟩
  chord_chord := by decide +kernel
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet := by decide +kernel
  noncrossing := by decide +kernel
  start_mid := by decide +kernel
  cover := cover_of_periodic _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Discs on the two loops alone. -/
def lollipop : PlaquetteCurves dumbbell (Fin 2) where
  trivalent := by decide +kernel
  mid := lollipopMid
  corner := fun _ => 0
  chord :=
    (Equiv.swap (lollipopPoint 0 false true 0 (by decide))
        (lollipopPoint 1 false true 0 (by decide))).trans
      (Equiv.swap (lollipopPoint 4 false true 0 (by decide))
        (lollipopPoint 5 false true 0 (by decide)))
  start p := ⟨startDart p, false, true, ⟨0, by revert p; decide +kernel⟩⟩
  chord_chord := by decide +kernel
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet := by decide +kernel
  noncrossing := by decide +kernel
  start_mid := by decide +kernel
  cover := cover_of_periodic _ _ 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Distances of the gaps of `bridge` from one of them. -/
abbrev bridgeRank : Fin 6 → List (List ℕ) :=
  ![[[0], [3, 11, 3], [1], [2]], [[1], [3, 11, 4], [2], [3]], [[2], [4, 10, 3], [1], [2]],
    [[3], [4, 9, 5], [4], [5]], [[5], [6, 8], [6], [7]], [[5], [8, 5], [4], [5]]]

/-- Distances of the gaps of `projective` from one of them. -/
abbrev projectiveRank : Fin 6 → List (List ℕ) :=
  ![[[0], [3, 9, 3], [1], [2]], [[1], [3, 9, 4], [2], [3]], [[2], [4, 8, 3], [1], [2]],
    [[3], [4, 7, 5], [4], [5]], [[5], [6, 6, 7], [5, 7], [6, 7]],
    [[6], [8, 5, 7], [7, 4], [8, 5]]]

/-- Distances of the gaps of `finger` from one of them. -/
abbrev fingerRank : Fin 6 → List (List ℕ) :=
  ![[[0], [3, 3], [1], [2]], [[1], [3, 4], [2], [3]], [[2], [4, 10, 3], [1], [2]],
    [[3], [4, 9, 5], [4], [5]], [[5], [6, 8], [6], [7]], [[5], [8, 5], [4], [5]]]

/-- Distances of the gaps of `outer` from one of them. -/
abbrev outerRank : Fin 6 → List (List ℕ) :=
  ![[[0], [3, 3], [1], [2]], [[1], [3, 4], [2], [3]], [[2], [4, 4, 3], [1], [2]],
    [[3], [4, 5, 5], [4], [5]], [[5], [6, 6], [6], [7]], [[5], [6, 5], [4], [5]]]

/-- Distances of the gaps of `lollipop` from one of them. -/
abbrev lollipopRank : Fin 6 → List (List ℕ) :=
  ![[[0], [3, 3], [1], [2]], [[1], [3, 4], [2], [3]], [[2], [3], [1], [2]],
    [[3], [4], [4], [5]], [[5], [6, 8], [6], [7]], [[5], [8, 6], [4], [5]]]

/-- Distances of the gaps of `rimFinger` from one of them. -/
abbrev rimRank : Fin 6 → List (List ℕ) :=
  ![[[0], [3, 3], [1], [2]], [[1], [3, 4], [2], [3]], [[2, 11], [3, 12], [12, 1], [13, 2]],
    [[10, 3], [11, 4], [4, 9], [5, 10]], [[8], [11, 6], [7], [6]], [[8], [5, 11], [9], [10]]]

set_option synthInstance.maxSize 2000 in
/-- One ball is left beside the two discs of `bridge`. -/
theorem natCard_pieces_bridge : Nat.card (Quot bridge.AreAdjacent) = 1 :=
  natCard_pieces_eq_one bridge ⟨0, false, false, 0⟩
    (fun g => rankOf bridgeRank g.1 g.2.1 g.2.2.1 g.2.2.2) (by decide +kernel)

set_option synthInstance.maxSize 2000 in
/-- One ball is left beside the two discs of `projective`. -/
theorem natCard_pieces_projective : Nat.card (Quot projective.AreAdjacent) = 1 :=
  natCard_pieces_eq_one projective ⟨0, false, false, 0⟩
    (fun g => rankOf projectiveRank g.1 g.2.1 g.2.2.1 g.2.2.2) (by decide +kernel)

set_option synthInstance.maxSize 2000 in
/-- One piece of the surface is left beside the two discs of `finger`. -/
theorem natCard_pieces_finger : Nat.card (Quot finger.AreAdjacent) = 1 :=
  natCard_pieces_eq_one finger ⟨0, false, false, 0⟩
    (fun g => rankOf fingerRank g.1 g.2.1 g.2.2.1 g.2.2.2) (by decide +kernel)

set_option synthInstance.maxSize 2000 in
/-- One piece of the surface is left beside the two discs of `lollipop`. -/
theorem natCard_pieces_lollipop : Nat.card (Quot lollipop.AreAdjacent) = 1 :=
  natCard_pieces_eq_one lollipop ⟨0, false, false, 0⟩
    (fun g => rankOf lollipopRank g.1 g.2.1 g.2.2.1 g.2.2.2) (by decide +kernel)

set_option synthInstance.maxSize 2000 in
/-- One piece of the surface is left beside the two discs of `rimFinger`. -/
theorem natCard_pieces_rimFinger : Nat.card (Quot rimFinger.AreAdjacent) = 1 :=
  natCard_pieces_eq_one rimFinger ⟨0, false, false, 0⟩
    (fun g => rankOf rimRank g.1 g.2.1 g.2.2.1 g.2.2.2) (by decide +kernel)

set_option synthInstance.maxSize 2000 in
/-- One piece of the surface is left beside the disc of `outer`. -/
theorem natCard_pieces_outer : Nat.card (Quot outer.AreAdjacent) = 1 :=
  natCard_pieces_eq_one outer ⟨0, false, false, 0⟩
    (fun g => rankOf outerRank g.1 g.2.1 g.2.2.1 g.2.2.2) (by decide +kernel)

end DumbbellCurves

end LatticeConjectures
