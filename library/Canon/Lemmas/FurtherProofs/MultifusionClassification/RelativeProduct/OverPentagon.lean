import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.OverAssociativity
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Pentagon

/-!
# The pentagon of the product over super vector spaces

## Main results

* `overAssoc_pentagon`: the associativity of products over `sVect` satisfies the pentagon identity.
-/

universe u

open CategoryTheory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open RelativeProduct

variable {k : Type u} [Field k] [IsAlgClosed k] {ι : Type}

/-- The pentagon for products over `sVect`. -/
theorem overAssoc_pentagon (X V W Z : CentralCat.{u, u} k ι (SuperVec k).1) :
    overAssoc (over X V) W Z ≫ overAssoc X V (over W Z) =
      overMap (overAssoc X V W) (𝟙 Z) ≫ overAssoc X (over V W) Z ≫
        overMap (𝟙 X) (overAssoc V W Z) := by
  have e₁ : over (over (over X V) W) Z = secondProduct (secondProduct (secondProduct X V) W) Z :=
    (over_over_eq (over X V) W Z).trans
      (congrArg (fun A => secondProduct (secondProduct A W) Z) (over_eq X V))
  have e₂ : over (over X V) (over W Z) = secondProduct (secondProduct X V) (secondProduct W Z) :=
    (over_over_eq X V (over W Z)).trans (congrArg (secondProduct _) (over_eq W Z))
  have e₃ : over X (over V (over W Z)) = secondProduct X (secondProduct V (secondProduct W Z)) :=
    (over_eq X _).trans (congrArg (secondProduct X) (over_over_eq' V W Z))
  have e₄ : over (over X (over V W)) Z = secondProduct (secondProduct X (secondProduct V W)) Z :=
    (over_eq _ Z).trans (congrArg (secondProduct · Z) (over_over_eq' X V W))
  have e₅ : over X (over (over V W) Z) = secondProduct X (secondProduct (secondProduct V W) Z) :=
    (over_eq X _).trans (congrArg (secondProduct X) (over_over_eq V W Z))
  have h₁ : overAssoc (over X V) W Z ≍ secondAssoc (secondProduct X V) W Z :=
    (overAssoc_heq _ W Z).trans (congr_arg_heq (secondAssoc · W Z) (over_eq X V))
  have h₂ : overAssoc X V (over W Z) ≍ secondAssoc X V (secondProduct W Z) :=
    (overAssoc_heq X V _).trans (congr_arg_heq (secondAssoc X V) (over_eq W Z))
  have h₃ : overMap (overAssoc X V W) (𝟙 Z) ≍ mapSecond (secondAssoc X V W) (𝟙 Z) :=
    (overMap_heq _ _).trans (mapSecond_heq (over_over_eq X V W) (over_over_eq' X V W) rfl rfl
      (overAssoc_heq X V W) .rfl)
  have h₄ : overAssoc X (over V W) Z ≍ secondAssoc X (secondProduct V W) Z :=
    (overAssoc_heq X _ Z).trans (congr_arg_heq (secondAssoc X · Z) (over_eq V W))
  have h₅ : overMap (𝟙 X) (overAssoc V W Z) ≍ mapSecond (𝟙 X) (secondAssoc V W Z) :=
    (overMap_heq _ _).trans (mapSecond_heq rfl rfl (over_over_eq V W Z) (over_over_eq' V W Z) .rfl
      (overAssoc_heq V W Z))
  exact eq_of_heq ((heq_comp e₁ e₂ e₃ h₁ h₂).trans ((heq_of_eq (secondAssoc_pentagon X V W Z)).trans
    (heq_comp e₁ e₄ e₃ h₃ (heq_comp e₄ e₅ e₃ h₄ h₅)).symm))

end FurtherProofs.MultifusionClassification
