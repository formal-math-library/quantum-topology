/-
The distinguished edge of a piece.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.Subdivision

/-!
# The distinguished edge of a piece

Each piece of a marking of a connected surface with boundary has exactly one distinguished edge.

## Main result

* `FurtherTheorems.MaximalMarkings.existsUnique_distinguished`
-/

open scoped Manifold ContDiff
open Set FurtherTheory
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}

/-- **Each piece has exactly one distinguished edge**, unless the surface is closed. -/
theorem existsUnique_distinguished {g n : ℕ} (hS : IsOfType S g (n + 1) 0) (M : Marking X)
    {U : Set S} (hU : IsCutComponent I M.curves U) : ∃! A, A ∈ seamsIn M.distinguished U := by
  rcases isPieceStar M hU with ⟨R, a, _, _, φ, ⟨-, -, v, -, -, -, rfl⟩, -, -, -, hd⟩ | ⟨h, -⟩
  · rw [hd, image_singleton]
    exact ⟨_, rfl, fun _ h => h⟩
  · exact absurd h (not_isOfType_of_isAdapted hS ⟨_, Subset.rfl, hU⟩)

end FurtherTheorems.MaximalMarkings
