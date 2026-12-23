/-
The marks of a closed braid and the arcs of its closure diagram: the data for the contraction
of the level wiring onto the root wiring of the closure diagram.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Arcs
import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeHomology
import Canon.KhovanovRozansky.LinkHomology
import Canon.Braid.ClosureDiagram
import Canon.Lemmas.KhovanovRozansky.Moves.RootWiring

/-!
# The marks of a closed braid and the arcs of its closure diagram

The closure diagram of a braid word `w` on `m` strands has one arc from every letter, at each of
its two positions, to the next letter that crosses there, going down the braid and around the
closure.  The level wiring has a variable at every mark, that is, at every level between two
letters and every position: an arc of the diagram is a chain of arcs of the level wiring, and a
position at which no letter crosses is a closed chain.  This file names the marks that remain
when the chains are contracted, and the arc of the diagram on which a mark lies.

## Main definitions

* `KhovanovRozansky.Rasmussen.prevLetter`: the last letter crossing at a position that is met
  going up the braid from a level, and around the closure.
* `KhovanovRozansky.Rasmussen.FreePos`: the positions at which no letter crosses.
* `KhovanovRozansky.Rasmussen.rootMark`: the mark just below a letter on an arc of the closure
  diagram, and the mark at level `0` of a position at which no letter crosses.
* `KhovanovRozansky.Rasmussen.markRoot`: the arc of the closure diagram on which a mark lies, as
  the root dart at which the arc starts, or the position of the mark if no letter crosses there.
* `KhovanovRozansky.Rasmussen.markParent`, `markHeight`: the mark one level up, around the
  closure from level `0`, and a height that decreases along it on the marks that are contracted.
* `KhovanovRozansky.Rasmussen.removedMarks`, `keptCodes`, `freePositions`: the marks that are
  contracted, the factors of the level wiring other than the arcs ending at them, and the list
  of the positions at which no letter crosses.
-/

open MatrixFactorization

namespace KhovanovRozansky

namespace Rasmussen

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-! ### The last letter crossing at a position before a level -/

/-- The last letter of index less than `l` that crosses at the strand position `p`, if there is
one. -/
def lastLetterBelow (p : ℕ) : ℕ → Option (Fin w.length)
  | 0 => none
  | l + 1 =>
    if h : l < w.length then
      if Braid.Touches w p ⟨l, h⟩ then some ⟨l, h⟩ else lastLetterBelow p l
    else lastLetterBelow p l

/-- The last letter crossing at the strand position `p` that is met going up the braid from the
level `l`, and from the top around the closure to the bottom of the braid. -/
def prevLetter (p l : ℕ) : Option (Fin w.length) :=
  (lastLetterBelow w p l).or (lastLetterBelow w p w.length)

variable {w}

/-- There is no letter of index less than `l` crossing at `p` exactly when none of these letters
crosses at `p`. -/
theorem lastLetterBelow_eq_none_iff {p l : ℕ} :
    lastLetterBelow w p l = none ↔ ∀ j : Fin w.length, j.val < l → ¬ Braid.Touches w p j := by
  induction l with
  | zero => simp [lastLetterBelow]
  | succ l ih =>
    rw [lastLetterBelow]
    split_ifs with h ht
    · simp only [false_iff, not_forall]
      exact ⟨⟨l, h⟩, Nat.lt_succ_self l, not_not.2 ht⟩
    · rw [ih]
      refine ⟨fun H j hj => ?_, fun H j hj => H j (Nat.lt_succ_of_lt hj)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
      · exact H j h1
      · rwa [show j = ⟨l, h⟩ from Fin.ext h1]
    · rw [ih]
      exact ⟨fun H j hj => H j (by have := j.isLt; omega), fun H j hj => H j (by omega)⟩

/-- There is no last letter crossing at `p` exactly when no letter crosses at `p`. -/
theorem prevLetter_eq_none_iff {p l : ℕ} :
    prevLetter w p l = none ↔ ∀ j : Fin w.length, ¬ Braid.Touches w p j := by
  rw [prevLetter, Option.or_eq_none_iff, lastLetterBelow_eq_none_iff, lastLetterBelow_eq_none_iff]
  exact ⟨fun H j => H.2 j j.isLt, fun H => ⟨fun j _ => H j, fun j _ => H j⟩⟩

variable (w)

/-! ### Marks and arcs of the closure diagram -/

/-- The strand positions at which no letter of `w` crosses. -/
abbrev FreePos : Type :=
  {s : Fin m // ∀ j : Fin w.length, ¬ Braid.Touches w s.val j}

/-- The closure diagram of `w` as a tangle diagram without end points. -/
abbrev closureTangle : TangleB.PD 0 0 :=
  TangleB.PD.ofLinkCode (Braid.closureDiagram w)

/-- The orientation of the closure diagram of `w` in which every strand runs down the braid. -/
abbrev closureTangleOrientation : (closureTangle w).Orientation :=
  linkOrientation (Braid.closureDiagram w) (Braid.closureOrientation w)

/-- The dart below the `j`-th letter at the strand position `p`: the arc of the closure diagram
from this letter to the next letter crossing at `p` starts there, so it is a root dart. -/
def belowRoot (j : Fin w.length) (p : ℕ) :
    RootDart (closureTangle w) (closureTangleOrientation w) :=
  ⟨Sum.inl (j, Braid.dartAt w j p true),
    Or.inr ⟨decide_eq_true ((Braid.dartAt_below_iff w j p true).2 rfl), rfl⟩⟩

/-- The marks that remain when the chains of arcs of the level wiring are contracted: for the
root dart below a letter, on the right (the dart `0`) or on the left, the mark just below the
letter at this position; for a position at which no letter crosses, its mark at level `0`. -/
def rootMark : RootDart (closureTangle w) (closureTangleOrientation w) ⊕ FreePos w → Mark w
  | Sum.inl ⟨Sum.inl x, _⟩ =>
    below w x.1 (if x.2 = 0 then rightPos (w.get x.1).1 else leftPos (w.get x.1).1)
  | Sum.inl ⟨Sum.inr p, _⟩ => p.elim (fun i => i.elim0) fun i => i.elim0
  | Sum.inr s => toLex (0, s.1)

/-- The arc of the closure diagram on which a mark lies, as the root dart at which the arc
starts: the dart below the last letter crossing at the position of the mark that is met going up
the braid from its level and around the closure.  If no letter crosses at the position of the
mark, it is this position. -/
def markRoot (r : Mark w) : RootDart (closureTangle w) (closureTangleOrientation w) ⊕ FreePos w :=
  if h : ∀ j : Fin w.length, ¬ Braid.Touches w (ofLex r).2.val j then Sum.inr ⟨(ofLex r).2, h⟩
  else Sum.inl (belowRoot w
    ((prevLetter w (ofLex r).2.val (ofLex r).1.val).get
      (Option.isSome_iff_ne_none.2 fun h' => h (prevLetter_eq_none_iff.1 h')))
    (ofLex r).2.val)

variable {w} in
/-- A mark at a position at which no letter crosses lies on the closed chain of this position. -/
theorem markRoot_of_forall_not_touches {r : Mark w}
    (h : ∀ j : Fin w.length, ¬ Braid.Touches w (ofLex r).2.val j) :
    markRoot w r = Sum.inr ⟨(ofLex r).2, h⟩ :=
  dif_pos h

variable {w} in
/-- A mark lies on the arc that starts below the last letter crossing at its position. -/
theorem markRoot_of_prevLetter {r : Mark w} {j : Fin w.length}
    (h : prevLetter w (ofLex r).2.val (ofLex r).1.val = some j) :
    markRoot w r = Sum.inl (belowRoot w j (ofLex r).2.val) := by
  have hne : ¬ ∀ j : Fin w.length, ¬ Braid.Touches w (ofLex r).2.val j := fun H => by
    rw [prevLetter_eq_none_iff.2 H] at h
    cases h
  rw [markRoot, dif_neg hne]
  simp only [h, Option.get_some]

/-- The mark one level up at the same position, and the mark at the last level for a mark at
level `0`. -/
def markParent (r : Mark w) : Mark w :=
  toLex (if h : (ofLex r).1 = 0 then Fin.last w.length else ((ofLex r).1.pred h).castSucc,
    (ofLex r).2)

/-- One level up from the mark just below a letter is the mark just above it. -/
theorem markParent_below (j : Fin w.length) (s : Fin m) :
    markParent w (below w j s) = above w j s := by
  simp [markParent, below, above]

/-- One level up from a mark at level `0` is the mark at the last level. -/
theorem markParent_zero (s : Fin m) :
    markParent w (toLex ((0 : Fin (w.length + 1)), s)) = toLex (Fin.last w.length, s) := by
  simp [markParent]

/-- A height on the marks that decreases from a contracted mark to the mark one level up, around
the closure: the level of the mark, raised by the number of levels if no letter above the mark
crosses at its position. -/
def markHeight (r : Mark w) : ℕ :=
  (ofLex r).1.val +
    if lastLetterBelow w (ofLex r).2.val (ofLex r).1.val = none then w.length + 1 else 0

/-- The marks that are contracted: the marks just below a letter at the positions at which it
does not cross, and the marks at level `0` at the positions at which some letter crosses. -/
def removedMarks : List (Mark w) :=
  ((List.finRange w.length).flatMap fun j =>
      ((List.finRange m).filter fun s =>
        s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1).map (below w j)) ++
    ((List.finRange m).filter fun s => ∃ j : Fin w.length, Braid.Touches w s.val j).map
      fun s => toLex ((0 : Fin (w.length + 1)), s)

variable {w} in
/-- The contracted marks: just below a letter at a position at which it does not cross, or at
level `0` at a position at which some letter crosses. -/
theorem mem_removedMarks {x : Mark w} :
    x ∈ removedMarks w ↔
      (∃ (j : Fin w.length) (s : Fin m),
        (s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1) ∧ below w j s = x) ∨
      ∃ s : Fin m, (∃ j : Fin w.length, Braid.Touches w s.val j) ∧
        toLex ((0 : Fin (w.length + 1)), s) = x := by
  simp only [removedMarks, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]

/-- The factors of the level wiring other than the arcs that end at a contracted mark: the
crossings of the letters, and the closing arcs at the positions at which no letter crosses. -/
def keptCodes : List (PieceCode (Mark w)) :=
  (List.ofFn fun j : Fin w.length =>
      PieceCode.crossing (!(w.get j).2)
        (below w j (rightPos (w.get j).1)) (below w j (leftPos (w.get j).1))
        (above w j (leftPos (w.get j).1)) (above w j (rightPos (w.get j).1))) ++
    ((List.finRange m).filter fun s => ∀ j : Fin w.length, ¬ Braid.Touches w s.val j).map fun s =>
      PieceCode.arc (toLex (Fin.last w.length, s)) (toLex (0, s))

/-- The list of the strand positions at which no letter of `w` crosses. -/
def freePositions : List (FreePos w) :=
  ((List.finRange m).filter fun s => ∀ j : Fin w.length, ¬ Braid.Touches w s.val j).pmap
    (fun s h => ⟨s, h⟩) fun _ hs => of_decide_eq_true (List.mem_filter.1 hs).2

end Rasmussen

end KhovanovRozansky
