/-
Associativity moves are no paths of two F-moves.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.FusionEnds
import Canon.Lemmas.FurtherNotions.SeamMovesTests.OuterCircle

/-!
# Associativity moves and F-moves

The F-move of Bakalov and Kirillov removes a cut whose edge is the last one of the piece outside and
the first one of the piece inside.  No two such moves, one of them backwards, make an associativity
move of a sphere with four holes, whatever edges are distinguished at its ends.

## Main result

* `FurtherNotions.SeamMoves.not_isFMove`
-/

open scoped Manifold ContDiff
open FurtherTheory FurtherTheorems.MaximalMarkings
open Surface hiding Marking MarkingClass

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' N N' K : Marking X}

/-- **An associativity move is no path of two plain F-moves**, also after any change of the
distinguished edges and isotopies at its ends. -/
theorem not_isFMove (hS : IsOfType S 0 4 0) (hM : M.curves.ncard = 1)
    (h : IsAssociativityMove M M') (hN : IsSame M N) (hN' : IsSame M' N') :
    ¬ (IsFMove N K ∧ IsFMove N' K) := by
  rintro ⟨hK, hK'⟩
  obtain ⟨φ, hφ, hφ', ho⟩ := h
  have hM' := ncard_curves_eq_one hM hφ hφ' ho
  obtain ⟨L, hL⟩ := exists_isDrawnCut_of_hasCutAt hS hM (.inl rfl) (by simpa using hφ)
  obtain ⟨L', hL'⟩ := exists_isDrawnCut_of_hasCutAt hS hM' (.inr rfl) (by simpa using hφ')
  exact hL.not_isSame hS hM hL'
    (hK.isSame hS hM hM' (.inl rfl) (.inr rfl) hL hL' hN hN' hK')

end FurtherNotions.SeamMoves
