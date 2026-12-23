/-
The laws of the images of sections under morphisms.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Laws
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.Composition

/-!
# The laws of the images of sections

Every morphism has a scalar at every curve of its target, since two Lagrangian subgroups have a
matrix of periods.  So images of sections compose, and the identity fixes every section when
images exist and are unique.

## Main results

* `LevelVacua.exists_isMorphismFactor`: existence of the scalars.
* `LevelVacua.IsSectionImage.comp_of_isSectionImage`, `LevelVacua.isSectionImage_one`: the laws.
-/

open BordismB BordismB.MarkedSurface CategoryTheory FarTopology.ConformalBlocks
open scoped Manifold

noncomputable section

namespace LevelVacua

variable {D : LevelData} {X Y Z : MarkedSurface.Labeled D.Label}

/-- **Every morphism has a scalar at every curve of its target.** -/
theorem exists_isMorphismFactor (f : X ⟶ Y) {m : ℕ} (c' : PointedCurve Y.toMarkedSurface m) :
    letI := c'.complexStructure.chartedSpace
    ∃ z, IsMorphismFactor f z := by
  obtain ⟨Λ, hΛ⟩ := exists_isFrameExponent c'.complexStructure f.toMorphism.isotopyClass
  exact ⟨_, Λ, hΛ, rfl⟩

/-- **Images of sections compose.** -/
theorem IsSectionImage.comp_of_isSectionImage (f : X ⟶ Y) (g : Y ⟶ Z) (Φ : sectionSpace X)
    (Ψ : sectionSpace Y) (Ω : sectionSpace Z) (h₁ : IsSectionImage f Φ Ψ)
    (h₂ : IsSectionImage g Ψ Ω) : IsSectionImage (f ≫ g) Φ Ω :=
  IsSectionImage.comp (exists_isMorphismFactor f) (exists_isMorphismFactor g) h₁ h₂

/-- **The identity fixes every section**, when images exist and are unique. -/
theorem isSectionImage_one (hX : ∀ Φ : sectionSpace X, ∃! Ψ, IsSectionImage (𝟙 X) Φ Ψ)
    (Φ : sectionSpace X) : IsSectionImage (𝟙 X) Φ Φ :=
  isSectionImage_id hX (exists_isMorphismFactor (𝟙 X)) Φ

end LevelVacua

end
