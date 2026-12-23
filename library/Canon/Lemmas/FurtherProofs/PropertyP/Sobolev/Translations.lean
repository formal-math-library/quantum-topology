/-
The inequality of Sobolev on framed four-manifolds whose ends have translations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Translations
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Ends

/-!
# The inequality of Sobolev and translations

## Main result

* `FurtherProofs.PropertyP.HasTranslations.exists_isSobolevPiece_univ`: the inequality of Sobolev
  on manifolds whose ends have translations.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold Module

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {τ : M → ℝ}

/-- **The inequality of Sobolev** on manifolds whose ends have translations. -/
theorem HasTranslations.exists_isSobolevPiece_univ (h : HasTranslations e τ)
    (he : IsLocalFrameOn I E ∞ e univ) (hE : finrank ℝ E = 4) (hτ : IsExhaustion e τ) :
    ∃ S : ℝ≥0, IsSobolevPiece I e univ S := by
  obtain ⟨σ, hσ, h1, h2⟩ := h 1 zero_le_one
  refine hτ.exists_isSobolevPiece_univ hE he (σ := σ.symm) hσ.symm fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := h2 x hx
  obtain ⟨h3, h4⟩ := h1 z hz
  exact ⟨σ.map_source h3, by rw [σ.left_inv h3, h4, add_sub_cancel_right]⟩

end FurtherProofs.PropertyP
