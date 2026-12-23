/-
The Drinfeld centre of a fusion category is non-degenerate when that category is indecomposable.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreNondegenerate
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.Indecomposable
import Canon.Lemmas.TensorCat.Column.Indecomposable
import Canon.Lemmas.TensorCat.DoubleCentralizerBraided
import Canon.TensorCat.IndecomposableMultifusion
import Canon.TensorCat.Nondegenerate

/-!
# Fusion categories with a non-degenerate centre

Fusion categories may have a decomposable unit object here. The centre of a direct sum of two
fusion categories is the direct sum of the two centres, and its unit object is not simple.

* `HigherFusion.IsCentreOf.isNondegenerate_iff`: the centre of a fusion category is a non-degenerate
  braided fusion category if and only if the fusion category is indecomposable.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace HigherFusion

variable {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] {Φ : FinTensorCat.{0, 0, 1} ℂ}

/-- The centre of a fusion category, unit not necessarily simple, is a non-degenerate braided fusion
category if and only if the fusion category is indecomposable. -/
theorem IsCentreOf.isNondegenerate_iff (h : IsCentreOf B Φ) (hΦ : IsFusionCat Φ) :
    IsNondegenerate ℂ B ↔ IsIndecomposableMultifusion ℂ Φ.carrier := by
  have := hΦ.1
  have hT : IsTensorEquivalent ℂ B (DrinfeldCenter Φ.carrier) :=
    let ⟨F, _, hF, hE⟩ := h
    ⟨F, inferInstance, hF, hE⟩
  constructor
  · rintro ⟨hB, -⟩
    have := hT.isFusion
    exact FurtherTheorems.CentreMonoidality.isIndecomposableMultifusion_of_isFusion_center
  · intro hI
    have hI' := FurtherTheorems.CentreMonoidality.isIndecomposable hI
    have := isFusion_center_of_isIndecomposable ℂ hI'
    have := hT.symm.isFusion
    exact (isNondegenerate_iff_hasTrivialMugerCenter ℂ).2
      (h.hasTrivialMugerCenter_iff.2 (hasTrivialMugerCenter_center_of_isIndecomposable ℂ hI'))

end HigherFusion
