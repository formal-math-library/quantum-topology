/-
Naturality of whiskerings and coherence cells for pasted squares.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Square

/-!
# Naturality of whiskerings for pasted squares

* `HigherFusion.Reduction.IsNatural.whiskerLeft`, `HigherFusion.Reduction.IsNatural.whiskerRight`:
  whiskerings of natural 2-morphisms are natural.
* `HigherFusion.Reduction.isNatural_associator`, `HigherFusion.Reduction.isNatural_leftUnitor`,
  `HigherFusion.Reduction.isNatural_rightUnitor`: so are the coherence cells.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D] {X Y Z W : D} {tX : X ⟶ X} {tY : Y ⟶ Y}
  {tZ : Z ⟶ Z} {tW : W ⟶ W}

/-- Left whiskerings of natural 2-morphisms are natural. -/
theorem IsNatural.whiskerLeft {F : X ⟶ Y} (σ : F ≫ tY ≅ tX ≫ F) {G G' : Y ⟶ Z}
    {τ : G ≫ tZ ≅ tY ≫ G} {τ' : G' ≫ tZ ≅ tY ≫ G'} {η : G ⟶ G'} (h : IsNatural τ τ' η) :
    IsNatural (pasteSquare σ τ) (pasteSquare σ τ') (F ◁ η) := by
  unfold IsNatural pasteSquare at *
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ F ◁ (η ▷ tZ ≫ τ'.hom) ⊗≫ σ.hom ▷ G' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F ◁ τ.hom ⊗≫ ((F ≫ tY) ◁ η ≫ σ.hom ▷ G') ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- Right whiskerings of natural 2-morphisms are natural. -/
theorem IsNatural.whiskerRight {F F' : X ⟶ Y} {σ : F ≫ tY ≅ tX ≫ F}
    {σ' : F' ≫ tY ≅ tX ≫ F'} {η : F ⟶ F'} (h : IsNatural σ σ' η) {G : Y ⟶ Z}
    (τ : G ≫ tZ ≅ tY ≫ G) :
    IsNatural (pasteSquare σ τ) (pasteSquare σ' τ) (η ▷ G) := by
  unfold IsNatural pasteSquare at *
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (η ▷ (G ≫ tZ) ≫ F' ◁ τ.hom) ⊗≫ σ'.hom ▷ G ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F ◁ τ.hom ⊗≫ (η ▷ tY ≫ σ'.hom) ▷ G ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

/-- Associators are natural. -/
theorem isNatural_associator {F : X ⟶ Y} {G : Y ⟶ Z} {H : Z ⟶ W} (σ : F ≫ tY ≅ tX ≫ F)
    (τ : G ≫ tZ ≅ tY ≫ G) (υ : H ≫ tW ≅ tZ ≫ H) :
    IsNatural (pasteSquare (pasteSquare σ τ) υ) (pasteSquare σ (pasteSquare τ υ))
      (α_ F G H).hom := by
  unfold IsNatural pasteSquare
  simp

/-- Left unitors are natural. -/
theorem isNatural_leftUnitor {F : X ⟶ Y} (σ : F ≫ tY ≅ tX ≫ F) :
    IsNatural (pasteSquare (idSquare tX) σ) σ (λ_ F).hom := by
  unfold IsNatural pasteSquare idSquare
  simp

/-- Right unitors are natural. -/
theorem isNatural_rightUnitor {F : X ⟶ Y} (σ : F ≫ tY ≅ tX ≫ F) :
    IsNatural (pasteSquare σ (idSquare tY)) σ (ρ_ F).hom := by
  unfold IsNatural pasteSquare idSquare
  simp

end HigherFusion.Reduction
