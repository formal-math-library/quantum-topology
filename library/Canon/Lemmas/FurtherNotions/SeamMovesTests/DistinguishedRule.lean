/-
The distinguished edges in associativity moves between pants decompositions with seams.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.Seams
import Canon.FurtherNotions.SeamMoves
import Canon.Surface.GraphMarking.Triangle

/-!
# The distinguished edges in the associativity move

The associativity move has a rule for the distinguished edges of markings by stars: in both pieces
they run to the cut.  Seams have no distinguished edges, so between pants decompositions with seams
every other rule gives the same move.

## Main result

* `FurtherNotions.SeamMoves.isAssociativityMove_iff_of_rule`
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar FurtherTheory

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}

/-- **The rule for the distinguished edges does not matter for seams.**  Between pants
decompositions with seams the associativity move is the same if its last condition, on the
distinguished edges in the sphere with four holes, is replaced by any other rule `P`. -/
theorem isAssociativityMove_iff_of_rule (P : (ℂ → S) → ℂ → Set S → Prop)
    {M M' : Marking X IsStraightTriangle} :
    IsAssociativityMove M M' ↔ ∃ φ : ℂ → S,
      (∀ N b, (N = M ∧ b = -1 ∨ N = M' ∧ b = 1) →
        IsPieceChart X (N.curves \ {φ '' sphere b 2}) (N.points ∪ X.markedPoints) 4 {-2, 0, 2} φ ∧
        φ '' sphere b 2 ∈ N.curves ∧ φ (b - 2 * Complex.I) ∈ N.points ∧
        (∀ A ∈ N.edges, Disjoint A (φ '' (openHoledDisc 4 {-2, 0, 2} ∩ {z | 0 < z.im}))) ∧
        ∀ A ∈ seamsIn N.distinguished (φ '' openHoledDisc 4 {-2, 0, 2}), P φ b A) ∧
      Marking.AgreeOutside (φ '' openHoledDisc 4 {-2, 0, 2}) M M' := by
  have hd : ∀ (N : Marking X IsStraightTriangle) (U : Set S) (Q : Set S → Prop),
      ∀ A ∈ seamsIn N.distinguished U, Q A := fun N U Q A hA => by
    simpa [N.distinguished_eq_empty fun _ _ _ _ h => h.2.2.1] using hA.1
  refine exists_congr fun φ => ⟨fun ⟨h, h', ho⟩ => ⟨?_, ho⟩, fun ⟨h, ho⟩ => ?_⟩
  · rintro N b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hd _ _ _⟩,
      ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, hd _ _ _⟩]
  · obtain ⟨h1, h2, h3, h4, -⟩ := h M (-1) (.inl ⟨rfl, rfl⟩)
    obtain ⟨h1', h2', h3', h4', -⟩ := h M' 1 (.inr ⟨rfl, rfl⟩)
    exact ⟨⟨h1, h2, h3, h4, hd _ _ _⟩, ⟨h1', h2', h3', h4', hd _ _ _⟩, ho⟩

end FurtherNotions.SeamMoves
