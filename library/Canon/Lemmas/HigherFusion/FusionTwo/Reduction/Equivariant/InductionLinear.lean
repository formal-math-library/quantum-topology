/-
Induction and forgetting are linear.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.HomCategory
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Forget
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.LiftFunctor

/-!
# Induction and forgetting are linear

* `HigherFusion.Reduction.ModuleMerge.forgetModule_isLinear`: forgetting.
* `HigherFusion.Reduction.ModuleMerge.LiftData.lift_isLinear`: lifts of linear module 2-functors.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.ModuleMerge

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k M] {A : ModuleTwoCategory MC M}
  {K : Type} [Mul K] (W : ModuleMerge A K) [∀ g, (W.mergeData.T g).IsLinear k]

/-- Forgetting the equivariant structure is linear. -/
theorem forgetModule_isLinear :
    letI := fun a b : W.mergeData.Equivariant ↦ MergeData.Equivariant.homPreadditive k a b
    letI := fun a b : W.mergeData.Equivariant ↦ MergeData.Equivariant.homLinear k a b
    W.forgetModule.toPseudofunctor.IsLinear k :=
  letI := fun a b : W.mergeData.Equivariant ↦ MergeData.Equivariant.homPreadditive k a b
  letI := fun a b : W.mergeData.Equivariant ↦ MergeData.Equivariant.homLinear k a b
  { additive := fun _ _ ↦ ⟨fun {_ _ _ _} ↦ rfl⟩
    linear := fun _ _ ↦ ⟨fun _ _ ↦ rfl⟩ }

variable {W} {N : Type u₃} [Bicategory.{w₃, v₃} N] {B : ModuleTwoCategory MC N}
  [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, CategoryTheory.Linear k (a ⟶ b)]
  {S : ModuleTwoFunctor B A} (L : W.LiftData S) [hS : S.toPseudofunctor.IsLinear k]

include hS in
/-- A lift of a linear module 2-functor is linear. -/
theorem LiftData.lift_isLinear :
    letI := fun a b : W.mergeData.Equivariant ↦ MergeData.Equivariant.homPreadditive k a b
    letI := fun a b : W.mergeData.Equivariant ↦ MergeData.Equivariant.homLinear k a b
    L.lift.toPseudofunctor.IsLinear k :=
  letI := fun a b : W.mergeData.Equivariant ↦ MergeData.Equivariant.homPreadditive k a b
  letI := fun a b : W.mergeData.Equivariant ↦ MergeData.Equivariant.homLinear k a b
  { additive := fun a b ↦ ⟨fun {_ _ _ _} ↦ Pointed.hom₂_ext (by
      have := Pseudofunctor.IsLinear.additive (k := k) (F := S.toPseudofunctor) a b
      exact (S.toPseudofunctor.mapFunctor a b).map_add)⟩
    linear := fun a b ↦ ⟨fun _ _ ↦ Pointed.hom₂_ext (by
      have := Pseudofunctor.IsLinear.linear (k := k) (F := S.toPseudofunctor) a b
      exact (S.toPseudofunctor.mapFunctor a b).map_smul _ _)⟩ }

end HigherFusion.Reduction.ModuleMerge
