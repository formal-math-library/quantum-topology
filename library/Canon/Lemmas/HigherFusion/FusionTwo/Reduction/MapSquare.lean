/-
Pseudofunctors carry squares and augmentations.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Retraction
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Images of squares under a pseudofunctor

* `HigherFusion.Reduction.mapSquare`: the image of a square.
* `HigherFusion.Reduction.isNatural_mapSquare`, `HigherFusion.Reduction.isNatural_mapSquare_id`,
  `HigherFusion.Reduction.isNatural_mapSquare_comp`: it respects the structure of the squares.
* `HigherFusion.Reduction.IsMonadNatural.map`, `HigherFusion.Reduction.IsAlgebra.map`,
  `HigherFusion.Reduction.Compat.map`: it preserves the conditions.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {B : Type u} [Bicategory.{w, v} B] {D : Type u₁} [Bicategory.{w₁, v₁} D] (P : B ⥤ᵖ D)
  {X Y Z : B} {tX : X ⟶ X} {tY : Y ⟶ Y} {tZ : Z ⟶ Z}

/-- The image of a square. -/
def mapSquare {F : X ⟶ Y} (σ : F ≫ tY ≅ tX ≫ F) : P.map F ≫ P.map tY ≅ P.map tX ≫ P.map F :=
  (P.mapComp F tY).symm ≪≫ P.map₂Iso σ ≪≫ P.mapComp tX F

/-- The image of a square, spelt out. -/
theorem mapSquare_hom {F : X ⟶ Y} (σ : F ≫ tY ≅ tX ≫ F) :
    (mapSquare P σ).hom = (P.mapComp F tY).inv ≫ P.map₂ σ.hom ≫ (P.mapComp tX F).hom :=
  rfl

/-- The image of a natural 2-morphism is natural. -/
theorem isNatural_mapSquare {F F' : X ⟶ Y} {σ : F ≫ tY ≅ tX ≫ F} {σ' : F' ≫ tY ≅ tX ≫ F'}
    {η : F ⟶ F'} (h : IsNatural σ σ' η) :
    IsNatural (mapSquare P σ) (mapSquare P σ') (P.map₂ η) := by
  unfold IsNatural at h ⊢
  have := congrArg P.map₂ h
  simp only [P.map₂_comp, P.map₂_whisker_right, P.map₂_whisker_left, Category.assoc] at this
  rw [← cancel_epi (P.mapComp F tY).hom, ← cancel_mono (P.mapComp tX F').inv]
  simpa [mapSquare_hom, Category.assoc] using this

/-- The comparison at an identity is natural. -/
theorem isNatural_mapSquare_id (t : X ⟶ X) :
    IsNatural (mapSquare P (idSquare t)) (idSquare (P.map t)) (P.mapId X).hom := by
  unfold IsNatural idSquare
  rw [mapSquare_hom]
  simp [P.map₂_left_unitor, P.map₂_right_unitor, P.map₂_iso_inv]

/-- The comparison at a composite is natural. -/
theorem isNatural_mapSquare_comp {F : X ⟶ Y} {G : Y ⟶ Z} (σ : F ≫ tY ≅ tX ≫ F)
    (τ : G ≫ tZ ≅ tY ≫ G) :
    IsNatural (mapSquare P (pasteSquare σ τ)) (pasteSquare (mapSquare P σ) (mapSquare P τ))
      (P.mapComp F G).hom := by
  unfold IsNatural pasteSquare
  simp [mapSquare_hom, P.map₂_whisker_left, P.map₂_whisker_right, P.map₂_associator, P.map₂_iso_inv]

/-- Images of monadic squares are monadic. -/
theorem IsMonadNatural.map {μX : tX ≫ tX ⟶ tX} {ηX : 𝟙 X ⟶ tX} {μY : tY ≫ tY ⟶ tY}
    {ηY : 𝟙 Y ⟶ tY} {F : X ⟶ Y} {σ : F ≫ tY ≅ tX ≫ F} (h : IsMonadNatural μX ηX μY ηY σ) :
    IsMonadNatural ((P.mapComp tX tX).inv ≫ P.map₂ μX) ((P.mapId X).inv ≫ P.map₂ ηX)
      ((P.mapComp tY tY).inv ≫ P.map₂ μY) ((P.mapId Y).inv ≫ P.map₂ ηY) (mapSquare P σ) := by
  constructor
  · have := congrArg P.map₂ h.one
    simp [P.map₂_whisker_left, P.map₂_whisker_right, P.map₂_left_unitor, P.map₂_right_unitor,
      P.map₂_iso_inv] at this
    simp [mapSquare_hom]
    rw [reassoc_of% this]
    simp
  · have := congrArg P.map₂ h.mul
    simp [P.map₂_whisker_left, P.map₂_whisker_right, P.map₂_associator, P.map₂_iso_inv] at this
    simp [mapSquare_hom]
    rw [← cancel_epi (P.map F ◁ (P.mapComp tY tY).hom),
      ← cancel_epi (P.mapComp F (tY ≫ tY)).hom, ← cancel_mono (P.mapComp tX F).inv]
    simpa using this

/-- Images of algebra augmentations are algebra augmentations. -/
theorem IsAlgebra.map {μ : tX ≫ tX ⟶ tX} {η : 𝟙 X ⟶ tX} {ε : tX ⟶ 𝟙 X} (h : IsAlgebra μ η ε) :
    IsAlgebra ((P.mapComp tX tX).inv ≫ P.map₂ μ) ((P.mapId X).inv ≫ P.map₂ η)
      (P.map₂ ε ≫ (P.mapId X).hom) := by
  constructor
  · rw [Category.assoc, ← P.map₂_comp_assoc, h.one, P.map₂_id]
    simp
  · rw [Category.assoc, ← P.map₂_comp_assoc, h.mul, P.map₂_comp, P.map₂_comp]
    simp [P.map₂_whisker_left, P.map₂_right_unitor]

/-- Images of compatible 1-morphisms are compatible. -/
theorem Compat.map {εX : tX ⟶ 𝟙 X} {εY : tY ⟶ 𝟙 Y} {F : X ⟶ Y} {σ : F ≫ tY ≅ tX ≫ F}
    (h : Compat εX εY σ) :
    Compat (P.map₂ εX ≫ (P.mapId X).hom) (P.map₂ εY ≫ (P.mapId Y).hom) (mapSquare P σ) := by
  unfold Compat at h ⊢
  have := congrArg P.map₂ h
  simp [P.map₂_whisker_left, P.map₂_whisker_right, P.map₂_left_unitor,
    P.map₂_right_unitor] at this
  rw [← cancel_epi (P.mapComp F tY).hom]
  simpa [mapSquare_hom, P.map₂_whisker_left, P.map₂_whisker_right] using this

end HigherFusion.Reduction
