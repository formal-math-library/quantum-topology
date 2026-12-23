/-
Underlying transformations of those into equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.LiftTransformation

/-!
# Underlying module transformations

A module transformation between module 2-functors into equivariant objects has an underlying
module transformation.

* `HigherFusion.Reduction.ModuleMerge.underlyingTransformation`: the underlying transformation.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.ModuleMerge

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}
  {K : Type} [Mul K] {N : Type u₂} [Bicategory.{w₂, v₂} N] {B : ModuleTwoCategory MC N}
  {W : ModuleMerge A K} {G G' : ModuleTwoFunctor B W.equivariantModule}

/-- The underlying module transformation of one into equivariant objects. -/
def underlyingTransformation (θ : G ⟶ G') : underlying G ⟶ underlying G' where
  trans :=
    { app := fun X => (θ.trans.app X).1.hom
      naturality := fun f =>
        (MergeData.Equivariant.forget W.mergeData).map₂Iso (θ.trans.naturality f)
      naturality_naturality := fun η => congrArg (fun t => t.1) (θ.trans.naturality_naturality η)
      naturality_id := fun X => congrArg (fun t => t.1) (θ.trans.naturality_id X)
      naturality_comp := fun f g => congrArg (fun t => t.1) (θ.trans.naturality_comp f g) }
  comparison c X := (MergeData.Equivariant.forget W.mergeData).map₂Iso (θ.comparison c X)
  comparison_naturality f x := congrArg (fun t => t.1) (θ.comparison_naturality f x)
  assoc_axiom a b X := congrArg (fun t => t.1) (θ.assoc_axiom a b X)
  unit_axiom X := congrArg (fun t => t.1) (θ.unit_axiom X)

end HigherFusion.Reduction.ModuleMerge
