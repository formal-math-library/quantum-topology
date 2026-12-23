/-
The two sides of a third move, with their states counted from the smoothings.
-/
import Canon.ClarkMorrisonWalker.MoveThree
import Canon.Lemmas.BarNatan.OverState
import Canon.Lemmas.BarNatan.ReidemeisterThreeCube

/-!
# The sides of a third move

The smoothings of a triangle do not depend on the heights of the strands if each state is given by
the smoothings that it chooses.  So what holds for the pictures of a third move is a finite matter
of two triangles, eight states of each and the directions of three strands.

## Main definitions and results

* `FurtherTheory.sideArcs`, `FurtherTheory.turn`, `FurtherTheory.isAgainst`: the arcs of a side of
  the move and its smoothed crossings.
* `FurtherTheory.IsMoveSide`: a smoothed diagram is a side of the move.
* `FurtherTheory.isMoveSide_moveSide`, `FurtherTheory.smoothing_moveSide`.
-/

noncomputable section

namespace FurtherTheory

open BarNatan _root_.ClarkMorrisonWalker _root_.ClarkMorrisonWalker.Triangle Sum
open BarNatan.OrientedTangleDiagram (triangle triangle' triangleStart)

/-- The arcs of the triangle before, `false`, or after the move. -/
abbrev sideArcs (i : Bool) : ArcDiagram (Fin 3) (fun _ => 4) 6 := cond i triArcs' triArcs

/-- The smoothings of the triangle before or after the move, the odd strands over. -/
abbrev sideModel (i : Bool) (u : Fin 3 → Bool) : Smoothing 6 := cond i (triModelR u) (triModelL u)

/-- The other dart on an arc of a smoothed crossing whose odd strand is over. -/
def turn (u : Bool) (p : Fin 4) : Fin 4 := (crossingSmoothing true u).pair p

/-- The crossing is smoothed against the directions. -/
def isAgainst (a b c : Bool) (u : Fin 3 → Bool) (k : Fin 3) : Bool :=
  triangleStart a b c (inr ⟨k, turn (u k) 0⟩) == triangleStart a b c (inr ⟨k, 0⟩)

/-- The end of the disk to which a strand leads from a point by some arcs, if any. -/
def leadsTo (i : Bool) (u : Fin 3 → Bool) : ℕ → ArcEnd (Fin 3) (fun _ => 4) 6 → Option (Fin 6)
  | 0, _ => none
  | n + 1, x => Sum.elim some
      (fun y => leadsTo i u n (inr ⟨y.1, turn (u y.1) y.2⟩)) ((sideArcs i).pair x)

section Side

variable {a b c : Bool}

/-- A point of a diagram whose crossings are numbered anew. -/
abbrev pointNo {n m : ℕ} (e : Fin n → Fin m) (x : ArcEnd (Fin n) (fun _ => 4) 6) :
    ArcEnd (Fin m) (fun _ => 4) 6 :=
  Sum.map id (fun y => ⟨e y.1, y.2⟩) x

/-- The smoothed diagram is that of a side of the move, its crossings being numbered. -/
structure IsMoveSide (i : Bool) (u : Fin 3 → Bool) (L : OrientedTangleDiagram [a, b, c, !a, !b, !c])
    (v : L.State) (e : Fin L.numCrossings → Fin 3) : Prop where
  injective : Function.Injective e
  start k p : L.start (inr ⟨k, p⟩) = triangleStart a b c (inr ⟨e k, p⟩)
  pair x : pointNo e (L.arcs.pair x) = (sideArcs i).pair (pointNo e x)
  turn k p : (crossingSmoothing (L.oddOver k) (v k)).pair p = turn (u (e k)) p

/-- A crossing of a side is smoothed against the directions if the arcs of its smoothing join darts
of one direction. -/
theorem IsMoveSide.isAgainst_eq {i : Bool} {u : Fin 3 → Bool}
    {L : OrientedTangleDiagram [a, b, c, !a, !b, !c]} {v : L.State}
    {e : Fin L.numCrossings → Fin 3} (h : IsMoveSide i u L v e) (k : Fin L.numCrossings) :
    isAgainst a b c u (e k) = true ↔ IsDisorientedIn L v k := by
  have h₃ : L.start (inr ⟨k, (3 : Fin 4)⟩) = !L.start (inr ⟨k, (1 : Fin 4)⟩) := L.start_opp k 1
  have h₁ : decide (L.sign k = 1) = ((L.start (inr ⟨k, (0 : Fin 4)⟩) ==
      L.start (inr ⟨k, (1 : Fin 4)⟩)) != L.oddOver k) := by
    unfold OrientedTangleDiagram.sign
    split_ifs with h
    · exact h.symm
    · simpa using h
  have h₄ : (crossingSmoothing (L.oddOver k) (v k)).pair 0 =
      if v k = L.oddOver k then 3 else 1 := by
    cases v k <;> cases L.oddOver k <;> rfl
  unfold isAgainst IsDisorientedIn
  rw [← h.turn k 0, ← h.start, ← h.start, h₄, h₁]
  split_ifs with h₅
  · rw [h₃, h₅]
    generalize L.start (inr ⟨k, (0 : Fin 4)⟩) = x
    generalize L.start (inr ⟨k, (1 : Fin 4)⟩) = y
    generalize L.oddOver k = z
    revert x y z
    decide
  · rw [Bool.eq_not_of_ne h₅]
    generalize L.start (inr ⟨k, (0 : Fin 4)⟩) = x
    generalize L.start (inr ⟨k, (1 : Fin 4)⟩) = y
    generalize L.oddOver k = z
    revert x y z
    decide

end Side

section MoveSide

variable {h : Equiv.Perm (Fin 3)} {a b c : Bool}

/-- The crossings of a side of the move are numbered `0`, `1`, `2`. -/
def crossingNo : ∀ i, Fin (moveSide h a b c i).1.numCrossings ≃ Fin 3
  | false => .refl _
  | true => .refl _

/-- The state of a side of the move with the odd strands over that gives the same smoothing. -/
def sideState : ∀ i, (moveSide h a b c i).1.State → Fin 3 → Bool
  | false => (TangleDiagram.triangle h).overState
  | true => (TangleDiagram.triangle' h).overState

/-- A side of the move is one. -/
theorem isMoveSide_moveSide (i : Bool) (v : (moveSide h a b c i).1.State) :
    IsMoveSide i (sideState i v) (moveSide h a b c i).1 v (crossingNo i) := by
  have key : ∀ o s p, (crossingSmoothing o s).pair p = turn (s == o) p := by decide
  have hid : ∀ y : ArcEnd (Fin 3) (fun _ => 4) 6, pointNo id y = y := by rintro (q | y) <;> rfl
  cases i <;>
    exact ⟨Function.injective_id, fun _ _ => rfl,
      fun x => (hid _).trans (congrArg (ArcDiagram.pair _) (hid x).symm), fun k p => key _ _ _⟩

/-- The smoothings of a side of the move have the arcs and as many circles as their models. -/
theorem smoothing_moveSide (i : Bool) (v : (moveSide h a b c i).1.State) :
    (∀ q, ((moveSide h a b c i).1.smoothing v).pair q = (sideModel i (sideState i v)).pair q) ∧
      Fintype.card ((moveSide h a b c i).1.smoothing v).Loop =
        Fintype.card (sideModel i (sideState i v)).Loop := by
  cases i
  · show (∀ q, ((TangleDiagram.triangle h).smoothing v).pair q = _) ∧
      Fintype.card ((TangleDiagram.triangle h).smoothing v).Loop = _
    rw [(TangleDiagram.triangle h).smoothing_eq_overState v]
    exact triModelL_isTriModel _
  · show (∀ q, ((TangleDiagram.triangle' h).smoothing v).pair q = _) ∧
      Fintype.card ((TangleDiagram.triangle' h).smoothing v).Loop = _
    rw [(TangleDiagram.triangle' h).smoothing_eq_overState v]
    exact triModelR_isTriModel _

end MoveSide

end FurtherTheory
