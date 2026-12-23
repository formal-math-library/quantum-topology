/-
The rule for the distinguished edges does not enter the Lego–Teichmüller graph.
-/
import Canon.Lemmas.FurtherNotions.SeamMovesTests.DistinguishedRule
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The Lego–Teichmüller graph does not depend on the rule for distinguished edges

The theorem above the associativity move, `Surface.legoGraph_connected`, is about the graph of all
pants decompositions with seams and the four kinds of moves between them.  Its associativity moves
come with a rule for the distinguished edges of markings by stars.  The graph is the same with every
other rule.

## Main results

* `FurtherNotions.SeamMoves.IsAssociativityMoveBy P M M'`: the associativity move with the rule `P`.
* `FurtherNotions.SeamMoves.legoGraph_eq_of_rule`: the graph is the same for every rule.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar FurtherTheory

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}

/-- The associativity move `FurtherNotions.IsAssociativityMove` with another rule for the distinguished
edges: in the chart `φ` of the sphere with four holes, a distinguished edge `A` of the marking whose
cut is the image of the circle `|z - b| = 2` has to satisfy `P φ b A`, in place of ending at the
cut. -/
def IsAssociativityMoveBy {𝒢 : GraphFamily} (P : (ℂ → S) → ℂ → Set S → Prop)
    (M M' : Marking X 𝒢) : Prop :=
  ∃ φ : ℂ → S,
    (∀ N b, (N = M ∧ b = -1 ∨ N = M' ∧ b = 1) →
      IsPieceChart X (N.curves \ {φ '' sphere b 2}) (N.points ∪ X.markedPoints) 4 {-2, 0, 2} φ ∧
      φ '' sphere b 2 ∈ N.curves ∧ φ (b - 2 * Complex.I) ∈ N.points ∧
      (∀ A ∈ N.edges, Disjoint A (φ '' (openHoledDisc 4 {-2, 0, 2} ∩ {z | 0 < z.im}))) ∧
      ∀ A ∈ seamsIn N.distinguished (φ '' openHoledDisc 4 {-2, 0, 2}), P φ b A) ∧
    Marking.AgreeOutside (φ '' openHoledDisc 4 {-2, 0, 2}) M M'

variable [FiniteDimensional ℝ E] [T2Space S]

/-- **The Lego–Teichmüller graph does not depend on the rule for the distinguished edges.**  The
graph of `Surface.legoGraph_connected`, whose edges are the twist, braiding, associativity and
S-moves between pants decompositions with seams, is the same if the associativity moves follow any
other rule `P` for the distinguished edges. -/
theorem legoGraph_eq_of_rule (P : (ℂ → S) → ℂ → Set S → Prop) :
    (SimpleGraph.fromRel fun a b : MarkingClass X IsStraightTriangle =>
      ∃ M M' : FurtherTheory.Marking X IsStraightTriangle, ⟦M⟧ = a ∧ ⟦M'⟧ = b ∧
        (IsDehnTwistMove M M' ∨ IsBraidingMove M M' ∨ IsAssociativityMove M M' ∨
          IsSMove M M')) =
    SimpleGraph.fromRel fun a b : MarkingClass X IsStraightTriangle =>
      ∃ M M' : FurtherTheory.Marking X IsStraightTriangle, ⟦M⟧ = a ∧ ⟦M'⟧ = b ∧
        (IsDehnTwistMove M M' ∨ IsBraidingMove M M' ∨ IsAssociativityMoveBy P M M' ∨
          IsSMove M M') := by
  have h (M M' : FurtherTheory.Marking X IsStraightTriangle) :
      IsAssociativityMove M M' ↔ IsAssociativityMoveBy P M M' := isAssociativityMove_iff_of_rule P
  simp only [h]

end FurtherNotions.SeamMoves
