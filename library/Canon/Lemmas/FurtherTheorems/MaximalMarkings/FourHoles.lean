/-
The exchange of two cuts in a sphere with four holes.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawCuts

/-!
# Two cuts in a sphere with four holes

Let a piece of a marking be drawn as the disc of radius four with holes about `-2`, `0` and `2`.
There are markings with a cut around the first two holes and with one around the last two which are
exchanged by an A-move.

## Main result

* `FurtherTheorems.MaximalMarkings.IsLowerChart.exists_isAMove`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M : Marking X} {φ : ℂ → S}

/-- **Drawn cuts which an A-move exchanges.** -/
theorem IsLowerChart.exists_isAMove (h : IsLowerChart M 4 {-2, 0, 2} φ) :
    ∃ K K' : Marking X, IsDrawnCut 4 {-2, 0, 2} φ (-1) 2 K M ∧
      IsDrawnCut 4 {-2, 0, 2} φ 1 2 K' M ∧ IsAMove K K' := by
  have key : ∀ b : ℝ, b = -1 ∨ b = 1 → ∃ K : Marking X, IsDrawnCut 4 {-2, 0, 2} φ b 2 K M ∧
      Marking.AgreeOutside (φ '' openHoledDisc 4 {-2, 0, 2}) K M ∧
      IsDrawnBelow K 4 {-2, 0, 2} {sphere (b : ℂ) 2} {s | b - 2 * Complex.I ∈ s} φ := by
    intro b hb
    obtain ⟨h', -, ho⟩ := isRoundCut_four hb
    obtain ⟨K, hK, hKM, hKd⟩ := h.exists_isDrawnCut_isDrawnBelow h' (Or.inr ⟨ho, rfl⟩)
    refine ⟨K, hK, hKM, ?_⟩
    convert hKd using 1
    exact Set.ext fun s => (or_iff_left_of_imp And.left).symm
  obtain ⟨K, hK, hKM, hKd⟩ := key (-1) (Or.inl rfl)
  obtain ⟨K', hK', hKM', hKd'⟩ := key 1 (Or.inr rfl)
  obtain ⟨h₁, -, h₂, h₃, h₄, h₅⟩ := hKM
  obtain ⟨h₁', -, h₂', h₃', h₄', h₅'⟩ := hKM'
  refine ⟨K, K', hK, hK', φ, ⟨h₁, h₁', h₂.trans h₂'.symm, h₃.trans h₃'.symm, h₄.trans h₄'.symm,
    h₅.trans h₅'.symm⟩, ?_, ?_⟩
  · simpa using hKd
  · simpa using hKd'

end FurtherTheorems.MaximalMarkings
