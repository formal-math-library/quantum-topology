import Canon.Lemmas.Tangle.Ribbon.ClassInvariants
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.Pivotal.Ribbon

/-!
# The inverse of a ribbon structure

A twist and its inverse are both balanced with one braiding only if the fourth power of the twist
is trivial at every object with duals.  In framed tangles four full turns of a strand are not
trivial, so there the inverse of the twist is no twist: the braiding fixes the direction of the
turn.

## Main results

* `TensorCat.IsRibbon.not_isTwist_symm`
* `HigherFusion.not_isTwist_symm_twist`
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- If four applications of a ribbon structure are not trivial at an object, its inverse is not
balanced with the braiding. -/
theorem IsRibbon.not_isTwist_symm (h : IsRibbon θ) (X : C)
    (hX : θ.hom.app X ≫ θ.hom.app X ≫ θ.hom.app X ≫ θ.hom.app X ≠ 𝟙 X) :
    ¬ IsTwist θ.symm := by
  intro h'
  refine hX ?_
  let f : X ⟶ X := θ.hom.app X
  let Y : C := Xᘁ
  have n := θ.hom.naturality (η_ X Y)
  have n' := θ.inv.naturality (η_ X Y)
  rw [h.1.app_unit] at n
  rw [show θ.inv.app (𝟙_ C) = 𝟙 (𝟙_ C) from h'.app_unit] at n'
  replace n : η_ X Y ≫ (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) = η_ X Y := by
    simpa [h.1 X Y] using n
  replace n' : η_ X Y ≫ (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.inv.app X ⊗ₘ θ.inv.app Y) = η_ X Y := by
    simpa [show θ.inv.app (X ⊗ Y) = _ from h' X Y] using n'
  -- the double braiding after the coevaluation is the twist and also its inverse
  have e₁ : η_ X Y ≫ (β_ X Y).hom ≫ (β_ Y X).hom = η_ X Y ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) := by
    have hu : (θ.inv.app X ⊗ₘ θ.inv.app Y) ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) = 𝟙 (X ⊗ Y) := by
      rw [tensorHom_comp_tensorHom, Iso.inv_hom_id_app, Iso.inv_hom_id_app]
      exact id_tensorHom_id X Y
    refine Eq.trans ?_ (congrArg (· ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y)) n')
    simp only [Category.assoc]
    exact (congrArg (η_ X Y ≫ ·) (congrArg ((β_ X Y).hom ≫ ·)
      ((congrArg ((β_ Y X).hom ≫ ·) hu).trans (Category.comp_id _)))).symm
  have e₂ : η_ X Y ≫ ((f ≫ f) ⊗ₘ (θ.hom.app Y ≫ θ.hom.app Y)) = η_ X Y := by
    rw [← tensorHom_comp_tensorHom]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (η_ X Y ≫ ·) (Category.assoc _ _ _)).trans n)))
  have e₃ : η_ X Y ≫ X ◁ θ.hom.app Y = η_ X Y ≫ f ▷ Y := by
    have hY : rightAdjointMate f = θ.hom.app Y := h.2 X
    rw [← hY]
    exact coevaluation_comp_rightAdjointMate f
  have e₄ : η_ X Y ≫ (f ≫ f ≫ f ≫ f) ▷ Y = η_ X Y := by
    conv_rhs => rw [← e₂]
    simp only [tensorHom_def', whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% e₃, ← whisker_exchange_assoc, reassoc_of% e₃]
    rfl
  calc f ≫ f ≫ f ≫ f = ((λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom) ≫
        (f ≫ f ≫ f ≫ f) := by
        rw [ExactPairing.evaluation_coevaluation_assoc]
        simp
    _ = (λ_ X).inv ≫ (η_ X Y ≫ (f ≫ f ≫ f ≫ f) ▷ Y) ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫
        (ρ_ X).hom := by
        simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
          ← whisker_exchange_assoc, rightUnitor_naturality, rightUnitor_naturality_assoc]
    _ = 𝟙 X := by
        rw [e₄, ExactPairing.evaluation_coevaluation_assoc]
        simp

end TensorCat

namespace HigherFusion

open TangleB

/-- Four full turns of a strand of framed tangles are not trivial. -/
theorem twist_app_fourth_ne_id :
    FT.twist.hom.app (FT.of [true]) ≫ FT.twist.hom.app (FT.of [true]) ≫
      FT.twist.hom.app (FT.of [true]) ≫ FT.twist.hom.app (FT.of [true]) ≠ 𝟙 (FT.of [true]) := by
  rw [show FT.twist.hom.app (FT.of [true]) = FT.fullTwist from FT.twistHom_singleton true]
  change FramedHom.comp FramedHom.twist (FramedHom.comp FramedHom.twist
    (FramedHom.comp FramedHom.twist FramedHom.twist)) ≠ FramedHom.strands [true]
  rw [FramedHom.comp_twist_twist, FramedHom.twist, FramedHom.comp_mk_twist,
    FramedHom.comp_mk_twist]
  exact FramedHom.mk_twist_ne_strands (by norm_num)

/-- The inverse of the twist of framed tangles is not balanced with their braiding. -/
theorem not_isTwist_symm_twist : ¬ TensorCat.IsTwist FT.twist.symm :=
  FT.isRibbon_twist.not_isTwist_symm (FT.of [true]) twist_app_fourth_ne_id

end HigherFusion
