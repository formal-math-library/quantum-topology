/-
The Whitehead clasp with a meridian, drawn with six crossings, has the standard diagram.
-/
import Canon.Hyperbolic.WhiteheadStructure
import Canon.Lemmas.Checks.CodeMoves.Reidemeister

/-!
# A diagram with six crossings of the Whitehead link

The Whitehead clasp is drawn in an annulus as two parallel strands that hook into one another, and a
circle around the two strands is added.  The crossings are numbered as follows: `0` and `1` are the
two crossings of the clasp, the outer and the inner one, and `2`, `3`, `4`, `5` are the crossings
with the circle, in their order along it.  A strand is pulled across a crossing of the clasp, and
the curl that remains is removed; this gives the standard diagram of the Whitehead link or its
mirror image.

## Main definitions and results

* `Knot.WhiteheadLink.code b`: the diagram; `Knot.WhiteheadLink.direction b`: its direction.
* `Knot.WhiteheadLink.exists_isDiagramOf_linkCode`: the standard diagram.
-/

open Diagram Hyperbolic.IsWhiteheadStructure
open scoped Manifold

namespace Knot.WhiteheadLink

/-- The table of the arcs. -/
def arcs : Fin 6 → Fin 4 → Fin 6 × ZMod 4 :=
  ![![(1, 2), (5, 1), (2, 1), (1, 3)], ![(3, 1), (4, 1), (0, 0), (0, 3)],
    ![(3, 2), (0, 2), (5, 0), (5, 3)], ![(4, 2), (1, 0), (2, 0), (4, 3)],
    ![(5, 2), (1, 1), (3, 0), (3, 3)], ![(2, 2), (0, 1), (4, 0), (2, 3)]]

/-- Whether the strand through the darts `1` and `3` is the upper one. -/
def upper (b : Bool) : Fin 6 → Bool := ![!b, b, false, false, true, true]

/-- The drawn link. -/
def code (b : Bool) : PD :=
  haveI : Fact (IsPlanarPairing fun d : Fin 6 × ZMod 4 => arcs d.1 d.2) :=
    ⟨isPlanarPairing_of_table (by decide)
      [0, 1, 2, 3, 3, 4, 1, 0, 5, 3, 2, 6, 7, 4, 3, 5, 5, 1, 4, 7, 6, 2, 1, 5]
      [0, 0, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 2, 1, 2, 2, 1, 1, 1, 2, 1, 3]
      [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (2, 0), (2, 3), (3, 0)]
      [0, 2, 1, 1, 1, 1] [0, 1, 1, 2, 2, 1] (by decide +kernel)⟩
  ⟨6, fun d => arcs d.1 d.2, by decide, by decide, PD.overOfOdd (upper b), PD.overOfOdd_rot _, 0⟩

/-- The direction of the drawn link. -/
def direction (b : Bool) : (code b).Orientation where
  out d := decide (d.2 = 0 ∨ d.2 = (![1, 3, 1, 3, 1, 3] : Fin 6 → ZMod 4) d.1)
  out_edge := by cases b <;> decide
  out_opp := by cases b <;> decide
  loopDir k := k.elim0

/-- The table of the arcs after a strand has been pulled across a crossing of the clasp. -/
def slidArcs : Bool → Fin 6 → Fin 4 → Fin 6 × ZMod 4
  | true => ![![(3, 1), (5, 1), (2, 1), (4, 1)], ![(1, 1), (1, 0), (3, 3), (4, 3)],
      ![(4, 2), (0, 2), (5, 0), (5, 3)], ![(5, 2), (0, 0), (4, 0), (1, 2)],
      ![(3, 2), (0, 3), (2, 0), (1, 3)], ![(2, 2), (0, 1), (3, 0), (2, 3)]]
  | false => ![![(2, 3), (0, 2), (0, 1), (5, 3)], ![(3, 1), (4, 1), (2, 1), (5, 1)],
      ![(5, 2), (1, 2), (4, 0), (0, 0)], ![(4, 2), (1, 0), (5, 0), (4, 3)],
      ![(2, 2), (1, 1), (3, 0), (3, 3)], ![(3, 2), (1, 3), (2, 0), (0, 3)]]

/-- The diagram after a strand has been pulled across a crossing of the clasp. -/
def slid (b : Bool) : PD :=
  haveI : Fact (IsPlanarPairing fun d : Fin 6 × ZMod 4 => slidArcs b d.1 d.2) := ⟨by
    cases b
    · exact isPlanarPairing_of_table (by decide)
        [0, 1, 2, 1, 3, 4, 5, 6, 0, 6, 5, 1, 7, 4, 3, 1, 1, 5, 4, 7, 1, 3, 6, 0]
        [0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 1, 5, 0, 2, 1, 3, 4, 2, 1, 1, 2, 2, 1, 2]
        [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (3, 0)]
        [0, 2, 3, 2, 0, 3] [0, 2, 1, 2, 2, 1] (by decide +kernel)
    · exact isPlanarPairing_of_table (by decide)
        [0, 1, 2, 3, 4, 5, 4, 6, 4, 3, 2, 7, 4, 1, 0, 6, 6, 0, 3, 4, 7, 2, 1, 4]
        [0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 1, 0, 2, 2, 1, 2, 1, 2, 1, 5, 1, 2, 1, 3]
        [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 3), (2, 3)]
        [0, 2, 1, 1, 1, 1] [0, 2, 1, 1, 1, 1] (by decide +kernel)⟩
  ⟨6, fun d => slidArcs b d.1 d.2, by cases b <;> decide, by cases b <;> decide,
    PD.overOfOdd (upper b), PD.overOfOdd_rot _, 0⟩

/-- A strand is pulled across a crossing of the clasp. -/
theorem isReidemeisterMove_slid (b : Bool) : (code b).IsReidemeisterMove (slid b) := by
  refine Or.inr (Or.inr (Or.inl ?_))
  cases b
  · exact ⟨((5 : Fin 6), 0), ((0 : Fin 6), 1), ((2 : Fin 6), 1), by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, rfl, Equiv.refl (Fin 6), 0, by decide, by decide⟩
  · exact ⟨((3 : Fin 6), 0), ((1 : Fin 6), 0), ((4 : Fin 6), 1), by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, rfl, Equiv.refl (Fin 6), 0, by decide, by decide⟩

/-- The standard diagram of the Whitehead link, and its mirror image for `b = true`. -/
def standard : Bool → PD
  | true => linkCode.mirror
  | false => linkCode

/-- The crossings of the standard diagram among those of the slid one. -/
def place : (b : Bool) → (standard b).Crossing → (slid b).Crossing
  | true => (![4, 0, 3, 2, 5] : Fin 5 → Fin 6)
  | false => (![2, 1, 5, 4, 3] : Fin 5 → Fin 6)

/-- The turn of the darts of the standard diagram at its crossings. -/
def turn : (b : Bool) → (standard b).Crossing → ZMod 4
  | true => (![3, 2, 0, 0, 1] : Fin 5 → ZMod 4)
  | false => (![3, 1, 0, 0, 1] : Fin 5 → ZMod 4)

/-- The remaining curl is removed. -/
theorem isReidemeisterMove_standard (b : Bool) : (standard b).IsReidemeisterMove (slid b) := by
  refine Or.inl (Or.inl ?_)
  cases b
  · exact ⟨false, ((0 : Fin 6), 1), by decide, by decide, place false, turn false, by decide⟩
  · exact ⟨true, ((1 : Fin 6), 0), by decide, by decide, place true, turn true, by decide⟩

/-- **The drawn link is a Whitehead link.** -/
theorem exists_isDiagramOf_linkCode {k : ℕ} {b : Bool}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : (code b).IsDiagramOf (direction b) L) : ∃ o, (standard b).IsDiagramOf o L :=
  (Checks.CodeMoves.exists_isDiagramOf_iff_of_isReidemeisterMove
    (isReidemeisterMove_standard b)).2
    ((Checks.CodeMoves.exists_isDiagramOf_iff_of_isReidemeisterMove
      (isReidemeisterMove_slid b)).1 ⟨_, h⟩)

end Knot.WhiteheadLink
