/-
Closing the last factor of a morphism on the right: the version of the proofs and the official one.
-/
import Canon.ModifiedTrace
import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Tensor
import Canon.Other.Proofs.Lemmas.Category.Ribbon
import Canon.TensorCat.PartialTrace
import Canon.TensorCat.TwistPivotal

/-!
# Closing a factor on the right is the partial trace

`Canon.closeRight w` closes the second factor of a morphism `w : X ⊗ Y ⟶ A ⊗ Yᘁᘁ` of a monoidal
category with duals by an arc on its right.  The official partial traces close the second factor
of a morphism `X ⊗ Y ⟶ A ⊗ Y`, with the help of an isomorphism from `Y` to its double dual: a
component of a natural isomorphism `ψ` in `TensorCat.partialTracePlus`, the pivotal isomorphism of
a twist `θ` in `ModifiedTrace.rightPartialTrace`.  Through this isomorphism, which turns morphisms
with values in `A ⊗ Y` into those with values in `A ⊗ Yᘁᘁ`, they are the same operation.

## Main results

* `Published2.Links.PartialTrace.closeRight_eq_partialTracePlus`: in a monoidal category with
  duals and a natural isomorphism to the double dual, for all morphisms `X ⊗ Y ⟶ X ⊗ Yᘁᘁ`.
* `Published2.Links.PartialTrace.closeRight_eq_rightPartialTrace`: in a braided category with
  duals and a twist, for all morphisms `X ⊗ Y ⟶ A ⊗ Yᘁᘁ`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.PartialTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The closure on the right of a morphism `f` followed by a morphism `p` from `Y` to its double
dual: the arc closing `f` carries `p`. -/
private theorem closeRight_comp_whiskerLeft {X A Y : C} (f : X ⊗ Y ⟶ A ⊗ Y) (p : Y ⟶ (Yᘁ)ᘁ) :
    Canon.closeRight (f ≫ A ◁ p) =
      (ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫ f ▷ (Yᘁ : C) ≫ (α_ A Y Yᘁ).hom ≫
        A ◁ (p ▷ (Yᘁ : C) ≫ ε_ Yᘁ (Yᘁ)ᘁ) ≫ (ρ_ A).hom := by
  simp [Canon.closeRight]

/-- Every morphism with values in `A ⊗ Yᘁᘁ` is one with values in `A ⊗ Y` followed by a given
isomorphism of `Y` with its double dual. -/
private theorem comp_inv_comp_hom {B A Y : C} (w : B ⟶ A ⊗ (Yᘁ)ᘁ) (p : Y ≅ (Yᘁ)ᘁ) :
    (w ≫ A ◁ p.inv) ≫ A ◁ p.hom = w := by
  simp

/-- The official partial trace `id ⊗ Tr₊` of an endomorphism `f` of `X ⊗ Y` is the closure on the
right, in the sense of the proofs, of `f` followed by the isomorphism of `Y` with its double
dual. -/
theorem partialTracePlus_eq_closeRight (ψ : 𝟭 C ≅ doubleDualFunctor C) {X Y : C}
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    TensorCat.partialTracePlus ψ f = Canon.closeRight (f ≫ X ◁ ψ.hom.app Y) := by
  refine Eq.trans ?_ (closeRight_comp_whiskerLeft f (ψ.hom.app Y)).symm
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

/-- **Closing a factor on the right is the partial trace.**  For every natural isomorphism `ψ` to
the double dual, the closure of `w : X ⊗ Y ⟶ X ⊗ Yᘁᘁ` in the sense of the proofs is the official
partial trace `id ⊗ Tr₊` of the endomorphism of `X ⊗ Y` that corresponds to `w` under `ψ`. -/
theorem closeRight_eq_partialTracePlus (ψ : 𝟭 C ≅ doubleDualFunctor C) {X Y : C}
    (w : X ⊗ Y ⟶ X ⊗ (Yᘁ)ᘁ) :
    Canon.closeRight w = TensorCat.partialTracePlus ψ (w ≫ X ◁ ψ.inv.app Y) :=
  ((partialTracePlus_eq_closeRight ψ _).trans
    (congrArg Canon.closeRight (comp_inv_comp_hom w (ψ.app Y)))).symm

variable [BraidedCategory C]

/-- The official right partial trace of `f : X ⊗ Y ⟶ A ⊗ Y` over `Y`, for a twist `θ`, is the
closure on the right, in the sense of the proofs, of `f` followed by the pivotal isomorphism of
`Y`, the twist followed by the Drinfeld isomorphism. -/
theorem rightPartialTrace_eq_closeRight (θ : 𝟭 C ≅ 𝟭 C) {X A Y : C} (f : X ⊗ Y ⟶ A ⊗ Y) :
    ModifiedTrace.rightPartialTrace θ Y f =
      Canon.closeRight (f ≫ A ◁ (θ.app Y ≪≫ TensorCat.drinfeldIso Y).hom) := by
  have h : TensorCat.drinfeldMorphism Y ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ = (β_ Y Yᘁ).hom ≫ ε_ Y Yᘁ :=
    Canon.drinfeldMorphism_whiskerRight_comp_evaluation Y
  rw [closeRight_comp_whiskerLeft, Iso.trans_hom, comp_whiskerRight, Category.assoc]
  exact (congrArg (fun e => (ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫ f ▷ (Yᘁ : C) ≫
    (α_ A Y Yᘁ).hom ≫ A ◁ (θ.hom.app Y ▷ (Yᘁ : C) ≫ e) ≫ (ρ_ A).hom) h).symm

/-- **Closing a factor on the right is the right partial trace of a ribbon category.**  For every
automorphism `θ` of the identity functor, in use the twist of a ribbon category, the closure of
`w : X ⊗ Y ⟶ A ⊗ Yᘁᘁ` in the sense of the proofs is the official right partial trace over `Y` of
the morphism `X ⊗ Y ⟶ A ⊗ Y` that corresponds to `w` under the pivotal isomorphism of `θ`. -/
theorem closeRight_eq_rightPartialTrace (θ : 𝟭 C ≅ 𝟭 C) {X A Y : C} (w : X ⊗ Y ⟶ A ⊗ (Yᘁ)ᘁ) :
    Canon.closeRight w = ModifiedTrace.rightPartialTrace θ Y
      (w ≫ A ◁ (θ.app Y ≪≫ TensorCat.drinfeldIso Y).inv) := by
  rw [rightPartialTrace_eq_closeRight, comp_inv_comp_hom]

end Published2.Links.PartialTrace
