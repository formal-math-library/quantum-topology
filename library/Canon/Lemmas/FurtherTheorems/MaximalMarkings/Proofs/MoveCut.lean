/-
The cut which an F-move removes, drawn in the marking after the move.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.BelowCut
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Removal
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Same

/-!
# F-moves add cuts backwards

Before an F-move the marking has one cut more.  This cut is a round circle in a chart of a piece of
the marking after the move, with its lowest point marked, or it lies in a closed sphere.

## Main results

* `FurtherTheorems.MaximalMarkings.IsFMove.exists_cut`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {M M' N' : Marking X}

/-- **The cut which an F-move removes.**  Before an F-move to a marking which is the same as `M`
there is, up to isotopy, one cut more than in `M`: a round circle in a chart of a piece, or a cut in
a closed sphere. -/
theorem IsFMove.exists_cut (h : IsFMove N' M') (hM : IsSame M' M) : ∃ N, IsSame N' N ∧
    ((∃ R a φ b r, IsDrawnCut R a φ b r N M) ∨ ∃ U : Set S, IsOfType U 0 0 0 ∧ IsCutIn U N M) := by
  obtain ⟨g, hg, hc, hp, he⟩ := isSame_iff.1 hM
  refine ⟨image g N', isSame_iff.2 ⟨g, hg, rfl, rfl, rfl⟩, ?_⟩
  rcases isFMove_image g h with ⟨R, a, b, r, φ, -, ho, hN, hM'⟩ | ⟨U, c, hU, ho, hN, hM'⟩
  · obtain ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆, h₇, h₈⟩ := isDrawnCut_of_isDrawnBelow ho hN hM'
    rw [hc, hp] at h₂
    rw [he] at h₃ h₇
    exact .inl ⟨R, a, φ, b, r, ⟨h₁, h₂, h₃⟩, h₄, hc ▸ h₅, hp ▸ h₆, h₇, h₈⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := isCutIn_of_sphere hU ho hN hM'
    exact .inr ⟨U, hU, hc ▸ h₁, hc ▸ h₂, hp ▸ h₃, he ▸ h₄⟩

end FurtherTheorems.MaximalMarkings
