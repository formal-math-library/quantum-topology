/-
A-moves between drawn cuts in a sphere with four holes.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.FourHoles
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.LowerStar
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Rigid
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RoundMap
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RowChart

/-!
# A-moves between drawn cuts

Let a piece of a marking be drawn as a disc with a row of three holes.  The markings with a cut
around the first two holes and with one around the last two are exchanged by an A-move.

## Main results

* `FurtherTheorems.MaximalMarkings.IsDrawnCut.exists_isAMove_of_isRoot`: cuts in two charts.
* `FurtherTheorems.MaximalMarkings.IsDrawnCut.exists_isAMove`: cuts in one chart.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M N N' : Marking X} {R b b' r r' : ℝ} {a : Finset ℂ} {φ : ℂ → S}

/-- The positions of the circles about `-1` and `1` in a row of three holes. -/
theorem card_holes_four : leftHoles {-2, 0, 2} (-1) 2 = ∅ ∧
    (innerHoles {-2, 0, 2} (-1) 2).card = 2 ∧
      (leftHoles {-2, 0, 2} 1 2).card = 1 ∧ (innerHoles {-2, 0, 2} 1 2).card = 2 := by
  have hre : ({-2, 0, 2} : Finset ℂ).image Complex.re = {-2, 0, 2} := by simp [Finset.image_insert]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [leftHoles, innerHoles, hre] <;>
    norm_num [Finset.filter_insert, Finset.filter_singleton, abs_of_pos, abs_of_neg]

/-- **The A-move in two charts.**  In a sphere with four holes the cut around the first two of three
holes in a row is exchanged by an A-move for the cut around the last two.  The cuts may be drawn in
different charts with the same edge from the outer circle. -/
theorem IsDrawnCut.exists_isAMove_of_isRoot {R' : ℝ} {a' : Finset ℂ} {φ' : ℂ → S} {A : Set S}
    (h : IsDrawnCut R a φ b r N M) (h' : IsDrawnCut R' a' φ' b' r' N' M)
    (hU : φ '' openHoledDisc R a = φ' '' openHoledDisc R' a') (hAM : A ∈ M.edges)
    (hA : IsRoot R a φ A) (hA' : IsRoot R' a' φ' A) (ha : a.card = 3) (ha' : a'.card = 3)
    (hl : leftHoles a b r = ∅) (hi : (innerHoles a b r).card = 2)
    (hl' : (leftHoles a' b' r').card = 1) (hi' : (innerHoles a' b' r').card = 2) :
    ∃ K K' : Marking X, IsSame N K ∧ IsSame N' K' ∧ IsAMove K K' := by
  have h₁ : IsRoundCut 4 {-2, 0, 2} (-1 : ℝ) 2 := (isRoundCut_four (Or.inl rfl)).1
  have h₂ : IsRoundCut 4 {-2, 0, 2} (1 : ℝ) 2 := (isRoundCut_four (Or.inr rfl)).1
  have hrow : IsRowDisc 4 {-2, 0, 2} := ⟨by norm_num, h₁.hole, h₁.disjoint⟩
  obtain ⟨e₁, e₂, e₃, e₄⟩ := card_holes_four
  have e₀ : ({-2, 0, 2} : Finset ℂ).card = 3 := by norm_num
  obtain ⟨ρ, hρ, hρR, hρc, hρp⟩ := exists_isRowMap h.isLowerChart.isRowDisc hrow h.isRoundCut h₁
    (ha.trans e₀.symm) (by rw [hl, e₁]) (by rw [hi, e₂])
  obtain ⟨ρ', hρ', hρR', hρc', hρp'⟩ := exists_isRowMap h'.isLowerChart.isRowDisc hrow
    h'.isRoundCut h₂ (ha'.trans e₀.symm) (by rw [hl', e₃]) (by rw [hi', e₄])
  obtain ⟨K, K', hK, hK', hKK'⟩ := (hρ.isLowerChart hrow h.isLowerChart).exists_isAMove
  exact ⟨K, K', (hρ.isDrawnCut hrow h₁ hρc hρp h).isSame_of_isRoot hK rfl hAM
    (hρ.isRoot hrow hρR hA) (hρ.isRoot hrow hρR hA),
    (hρ'.isDrawnCut hrow h₂ hρc' hρp' h').isSame_of_isRoot hK'
      (by rw [hρ'.image_openHoledDisc, hρ.image_openHoledDisc, hU]) hAM
      (hρ'.isRoot hrow hρR' hA') (hρ.isRoot hrow hρR hA), hKK'⟩

/-- **The A-move in any row of three holes.**  In a sphere with four holes the cuts around the
first two and around the last two of three holes in a row are exchanged by an A-move. -/
theorem IsDrawnCut.exists_isAMove (h : IsDrawnCut R a φ b r N M) (h' : IsDrawnCut R a φ b' r' N' M)
    (ha : a.card = 3) (hl : leftHoles a b r = ∅) (hi : (innerHoles a b r).card = 2)
    (hl' : (leftHoles a b' r').card = 1) (hi' : (innerHoles a b' r').card = 2) :
    ∃ K K' : Marking X, IsSame N K ∧ IsSame N' K' ∧ IsAMove K K' := by
  obtain ⟨A, hAM, hA⟩ := h.isLowerChart.exists_isRoot
  exact h.exists_isAMove_of_isRoot h' rfl hAM hA hA ha ha hl hi hl' hi'

end FurtherTheorems.MaximalMarkings
