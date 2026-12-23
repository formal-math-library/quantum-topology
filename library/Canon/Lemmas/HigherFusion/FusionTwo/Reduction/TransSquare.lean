/-
The naturality squares of a strong transformation.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MapSquare
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Naturality squares of a strong transformation

The naturality square of a strong transformation at an endomorphism respects images of
multiplications, units, augmentations and squares.

* `HigherFusion.Reduction.isMonadNatural_naturality`: images of monads.
* `HigherFusion.Reduction.compat_naturality`: images of augmentations.
* `HigherFusion.Reduction.isNatural_naturality`: images of squares.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {B : Type u} [Bicategory.{w, v} B] {D : Type u₁} [Bicategory.{w₁, v₁} D] {F G : B ⥤ᵖ D}
  (θ : Pseudofunctor.StrongTrans F G) {X Y : B} {b : X ⟶ X} {b' : Y ⟶ Y}

/-- The square at an endomorphism, from the component to the images. -/
def transSquare (b : X ⟶ X) : θ.app X ≫ G.map b ≅ F.map b ≫ θ.app X :=
  (θ.naturality b).symm

/-- It respects images of monads. -/
theorem isMonadNatural_naturality (μ : b ≫ b ⟶ b) (η : 𝟙 X ⟶ b) :
    IsMonadNatural ((F.mapComp b b).inv ≫ F.map₂ μ) ((F.mapId X).inv ≫ F.map₂ η)
      ((G.mapComp b b).inv ≫ G.map₂ μ) ((G.mapId X).inv ≫ G.map₂ η) (transSquare θ b) := by
  constructor
  · rw [← cancel_mono (θ.naturality b).hom]
    simp only [transSquare, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Bicategory.whiskerLeft_comp, comp_whiskerRight, θ.naturality_naturality]
    rw [← cancel_epi (θ.app X ◁ (G.mapId X).hom)]
    have h := θ.naturality_id X
    rw [← cancel_epi (θ.naturality (𝟙 X)).hom, reassoc_of% h]
    rw [← reassoc_of% h]
    simp
  · rw [← cancel_mono (θ.naturality b).hom]
    simp only [transSquare, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Bicategory.whiskerLeft_comp, comp_whiskerRight, θ.naturality_naturality]
    rw [← cancel_epi (θ.app X ◁ (G.mapComp b b).hom)]
    have h := θ.naturality_comp b b
    rw [← cancel_epi (θ.naturality (b ≫ b)).hom, reassoc_of% h]
    rw [← reassoc_of% h]
    simp

/-- It respects images of augmentations. -/
theorem compat_naturality (ε : b ⟶ 𝟙 X) :
    Compat (F.map₂ ε ≫ (F.mapId X).hom) (G.map₂ ε ≫ (G.mapId X).hom) (transSquare θ b) := by
  unfold Compat transSquare
  rw [Iso.symm_hom, ← cancel_epi (θ.naturality b).hom, Iso.hom_inv_id_assoc,
    Bicategory.whiskerLeft_comp, Category.assoc, ← reassoc_of% θ.naturality_naturality ε,
    reassoc_of% θ.naturality_id X]
  simp

/-- It respects images of squares. -/
theorem isNatural_naturality {x : X ⟶ Y} (σ : x ≫ b' ≅ b ≫ x) :
    IsNatural (pasteSquare (mapSquare F σ) (transSquare θ b'))
      (pasteSquare (transSquare θ b) (mapSquare G σ)) (θ.naturality x).hom := by
  unfold IsNatural pasteSquare transSquare
  simp only [mapSquare_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  have e₁ := θ.naturality_comp x b'
  have e₂ := θ.naturality_comp b x
  have e₃ := θ.naturality_naturality σ.hom
  have k₁ : (F.mapComp x b').hom ▷ θ.app Y ≫ (α_ _ _ _).hom ≫
      F.map x ◁ (θ.naturality b').hom ≫ (α_ _ _ _).inv ≫ (θ.naturality x).hom ▷ G.map b' =
      (θ.naturality (x ≫ b')).hom ≫ θ.app X ◁ (G.mapComp x b').hom ≫ (α_ _ _ _).inv := by
    rw [reassoc_of% e₁]
    simp
  calc _ = (𝟙 _ ⊗≫ F.map x ◁ (θ.naturality b').inv) ≫ (α_ _ _ _).inv ≫
        (F.mapComp x b').inv ▷ θ.app Y ≫
        ((F.mapComp x b').hom ▷ θ.app Y ≫ (α_ _ _ _).hom ≫
          F.map x ◁ (θ.naturality b').hom ≫ (α_ _ _ _).inv ≫ (θ.naturality x).hom ▷ G.map b') ≫
        ((α_ _ _ _).hom ≫ θ.app X ◁ ((G.mapComp x b').inv ≫ G.map₂ σ.hom ≫
          (G.mapComp b x).hom) ≫ (α_ _ _ _).inv ≫ (θ.naturality b).inv ▷ G.map x ≫
            (α_ _ _ _).hom) := by
        simp [bicategoricalComp]
    _ = (𝟙 _ ⊗≫ F.map x ◁ (θ.naturality b').inv) ≫ (α_ _ _ _).inv ≫
        (F.mapComp x b').inv ▷ θ.app Y ≫
        F.map₂ σ.hom ▷ θ.app Y ≫ ((θ.naturality (b ≫ x)).hom ≫ θ.app X ◁ (G.mapComp b x).hom) ≫
        (α_ _ _ _).inv ≫ (θ.naturality b).inv ▷ G.map x ≫ (α_ _ _ _).hom := by
        rw [k₁]
        simp only [Category.assoc, Bicategory.whiskerLeft_comp, Iso.inv_hom_id_assoc,
          Bicategory.whiskerLeft_hom_inv_assoc, reassoc_of% e₃]
    _ = _ := by
        rw [e₂]
        simp [bicategoricalComp]

end HigherFusion.Reduction
