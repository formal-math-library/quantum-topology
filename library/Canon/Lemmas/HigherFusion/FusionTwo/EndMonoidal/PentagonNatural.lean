import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.TensorSquare
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Associator

/-!
# Rebracketing fourfold horizontal composites

The two sides of a pentagon of associativity transformations are unit squares along equal
rebracketings of a fourfold horizontal composite.

## Main results

* `HigherFusion.isUnitSquare_assocTransNatApp`: the naturality of associativity is a unit square.
* `HigherFusion.pentagon_rebracket`: the two rebracketings agree.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace HigherFusion

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-- The naturality of associativity at an object is the rebracketing by the composition
constraint. -/
theorem isUnitSquare_assocTransNatApp {E E' : A ⥤ᵖ B} {F F' : B ⥤ᵖ C} {G G' : C ⥤ᵖ D}
    (σ : E ⟶ E') (τ : F ⟶ F') (υ : G ⟶ G') (a : A) :
    IsUnitSquare (assocTransNatApp σ τ υ a).hom
      ((G.mapComp (F.map (σ.app a)) (τ.app (E'.obj a))).hom ▷ υ.app (F'.obj (E'.obj a)) ≫
        (α_ _ _ _).hom) (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) :=
  (IsUnitSquare.mk _).of_eq (congrArg ((ρ_ _).hom ≫ ·) (Category.assoc _ _ _).symm) rfl

/-- The two rebracketings of a fourfold horizontal composite agree. -/
theorem pentagon_rebracket (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) {b₀ b₁ b₂ : B} {c : C} {d : D}
    (x : b₀ ⟶ b₁) (t : b₁ ⟶ b₂) (z : G.obj b₂ ⟶ c) (r : H.obj c ⟶ d) :
    H.map₂ ((G.mapComp x t).hom ▷ z ≫ (α_ _ _ _).hom) ▷ r ≫
        ((H.mapComp (G.map x) (G.map t ≫ z)).hom ▷ r ≫ (α_ _ _ _).hom) ≫
        (𝟙 (H.map (G.map x)) ▷ (H.map (G.map t ≫ z) ≫ r) ≫
          H.map (G.map x) ◁ ((H.mapComp (G.map t) z).hom ▷ r ≫ (α_ _ _ _).hom)) =
      ((H.mapComp (G.map (x ≫ t)) z).hom ▷ r ≫ (α_ _ _ _).hom) ≫
        (H.map₂ (G.mapComp x t).hom ≫ (H.mapComp (G.map x) (G.map t)).hom) ▷ (H.map z ≫ r) ≫
        (α_ _ _ _).hom := by
  rw [H.map₂_comp, H.map₂_whisker_right, H.map₂_associator]
  simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (H.mapComp (G.map (x ≫ t)) z).hom ▷ r ⊗≫
          H.map₂ (G.mapComp x t).hom ▷ (H.map z ≫ r) ⊗≫
          (H.mapComp (G.map x) (G.map t)).hom ▷ (H.map z ≫ r) ⊗≫
          H.map (G.map x) ◁ ((H.mapComp (G.map t) z).inv ≫ (H.mapComp (G.map t) z).hom) ▷ r ⊗≫
          𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

end HigherFusion
