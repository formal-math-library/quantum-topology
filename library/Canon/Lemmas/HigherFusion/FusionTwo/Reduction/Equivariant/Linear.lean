/-
Linearity of the module 2-category of equivariant objects.
-/
import Canon.HigherFusion.FusionTwo.LinearModule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.HomCategory
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Module

/-!
# The action on equivariant objects is linear

* `HigherFusion.Reduction.ModuleMerge.isLinear_equivariantModule`: linearity.
-/

universe t w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.ModuleMerge

variable (k : Type t) [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k M] {A : ModuleTwoCategory MC M} [A.IsLinear k]
  {K : Type} [Mul K] (W : ModuleMerge A K) [∀ g, (W.mergeData.T g).IsLinear k]

/-- The action on equivariant objects is linear. -/
theorem isLinear_equivariantModule :
    letI := fun a b : W.mergeData.Equivariant ↦ MergeData.Equivariant.homPreadditive k a b
    letI := fun a b : W.mergeData.Equivariant ↦ MergeData.Equivariant.homLinear k a b
    W.equivariantModule.IsLinear k := by
  let := fun a b : W.mergeData.Equivariant ↦ MergeData.Equivariant.homPreadditive k a b
  let := fun a b : W.mergeData.Equivariant ↦ MergeData.Equivariant.homLinear k a b
  exact
    { map₂_add_smul_right := fun η θ θ' r ↦ Pointed.hom₂_ext
        (ModuleTwoCategory.IsLinear.map₂_add_smul_right (A := A) η θ.1 θ'.1 r)
      map₂_add_smul_left := fun η η' θ r ↦ Pointed.hom₂_ext
        (ModuleTwoCategory.IsLinear.map₂_add_smul_left (A := A) η η' θ.1 r) }

end HigherFusion.Reduction.ModuleMerge
