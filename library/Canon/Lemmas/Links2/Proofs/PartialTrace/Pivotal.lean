/-
The right partial trace of a pivotal category: the version of the proofs and the official ones.
-/
import Canon.ModifiedTrace
import Canon.Other.Proofs.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Ribbon
import Canon.TensorCat.PartialTrace
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.TwistPivotal

/-!
# The right partial trace of a pivotal category

`Canon.rightPartialTrace W f` closes the factor `W` of a morphism `f : X ⊗ W ⟶ Y ⊗ W` of a pivotal
category on the right.  The official `ModifiedTrace.rightPartialTrace θ W f` does so in a braided
category with a twist `θ`, and `TensorCat.partialTracePlus ψ f` in a monoidal category with a
natural isomorphism `ψ` to the double dual, for endomorphisms `f` only.

In a braided category the pivotal structures correspond to the twists, through the Drinfeld
isomorphism, and the first two operations are the same for corresponding structures.  Without a
braiding the first and the third are the same for all endomorphisms.

## Main results

* `Published2.Links.PartialTrace.rightPartialTrace_eq_modifiedTrace`: the partial trace of a
  braided pivotal category is the official one for the twist of the pivotal structure.
* `Published2.Links.PartialTrace.modifiedTrace_eq_rightPartialTrace`: the official partial trace
  for a twist is the partial trace for the pivotal structure of the twist.
* `Published2.Links.PartialTrace.rightPartialTrace_eq_partialTracePlus`: in every pivotal category,
  for endomorphisms of a tensor product.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.PartialTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Braided

variable [BraidedCategory C]

/-- The evaluation on the other side that an isomorphism of `W` with its double dual gives: when
the isomorphism is `θ` followed by the Drinfeld morphism, it is the official one for `θ`. -/
private theorem evaluation_eq (θ : 𝟭 C ≅ 𝟭 C) (W : C) :
    (θ.hom.app W ≫ TensorCat.drinfeldMorphism W) ▷ (Wᘁ : C) ≫ ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) =
      ModifiedTrace.twistedEvaluation θ W := by
  have h : TensorCat.drinfeldMorphism W ▷ Wᘁ ≫ ε_ Wᘁ (Wᘁ)ᘁ = (β_ W Wᘁ).hom ≫ ε_ W Wᘁ :=
    Canon.drinfeldMorphism_whiskerRight_comp_evaluation W
  rw [comp_whiskerRight, Category.assoc, h]
  rfl

/-- The partial trace of the proofs depends on the pivotal structure through the isomorphism of
`W` with its double dual only. -/
private theorem rightPartialTrace_eq_of_iso [P : Canon.PivotalCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    {X Y : C} (W : C) (h : (P.pivotalIso W).hom = θ.hom.app W ≫ TensorCat.drinfeldMorphism W)
    (f : X ⊗ W ⟶ Y ⊗ W) :
    Canon.rightPartialTrace W f = ModifiedTrace.rightPartialTrace θ W f := by
  rw [Canon.rightPartialTrace, Canon.pivotalEvaluation, h, evaluation_eq]
  rfl

/-- **The right partial trace of a braided pivotal category is the official one.**  For every
morphism `f : X ⊗ W ⟶ Y ⊗ W` the partial trace of the proofs, taken with the pivotal structure `P`,
is the official right partial trace for the twist that `P` determines. -/
theorem rightPartialTrace_eq_modifiedTrace [P : Canon.PivotalCategory C] {X Y : C} (W : C)
    (f : X ⊗ W ⟶ Y ⊗ W) :
    Canon.rightPartialTrace W f =
      ModifiedTrace.rightPartialTrace
        (TensorCat.pivotalTwist C P.pivotalIso P.pivotalIso_naturality) W f :=
  rightPartialTrace_eq_of_iso _ W (by simp [TensorCat.pivotalTwist]) f

/-- The pivotal structure of a twist, in the version of the proofs. -/
@[instance_reducible]
def pivotalOfTwist (θ : 𝟭 C ≅ 𝟭 C) (h : TensorCat.IsTwist θ) : Canon.PivotalCategory C where
  pivotalIso := (TensorCat.twistPivotal θ h).pivotalIso
  pivotalIso_naturality := (TensorCat.twistPivotal θ h).pivotalIso_naturality
  pivotalIso_tensor := (TensorCat.twistPivotal θ h).pivotalIso_tensor

/-- The official right partial trace for a twist `θ` is the partial trace of the proofs for the
pivotal structure of `θ`. -/
theorem modifiedTrace_eq_rightPartialTrace (θ : 𝟭 C ≅ 𝟭 C) (h : TensorCat.IsTwist θ) {X Y : C}
    (W : C) (f : X ⊗ W ⟶ Y ⊗ W) :
    ModifiedTrace.rightPartialTrace θ W f =
      @Canon.rightPartialTrace C _ _ _ (pivotalOfTwist θ h) X Y W f :=
  (@rightPartialTrace_eq_of_iso C _ _ _ _ (pivotalOfTwist θ h) θ X Y W rfl f).symm

end Braided

/-- The pivotal isomorphisms of the proofs as a natural isomorphism to the double dual. -/
def pivotalNatIso (P : Canon.PivotalCategory C) : 𝟭 C ≅ doubleDualFunctor C :=
  NatIso.ofComponents P.pivotalIso P.pivotalIso_naturality

/-- **The right partial trace of a pivotal category is the official one on endomorphisms.**  With
or without a braiding, the partial trace of the proofs of an endomorphism `f` of `X ⊗ Y` over `Y`
is the official partial trace `id ⊗ Tr₊` for the pivotal isomorphisms. -/
theorem rightPartialTrace_eq_partialTracePlus [P : Canon.PivotalCategory C] {X Y : C}
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    Canon.rightPartialTrace Y f = TensorCat.partialTracePlus (pivotalNatIso P) f := by
  rw [Canon.rightPartialTrace, Canon.pivotalEvaluation, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rfl

end Published2.Links.PartialTrace
