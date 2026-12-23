/-
The unit of induction to equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.InductionComparison
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.InductionSquaresMem
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Underlying

/-!
# The unit of induction

A module transformation from forgetting to forgetting followed by the sum that has the
1-morphisms into the images as composites with the projections lifts to equivariant objects: it
is the unit of induction.

* `HigherFusion.Reduction.ModuleMergeData.inductionUnit`: the lifted transformation.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.ModuleMergeData

open ModuleTwoFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)]
  [LocallyLinear k M] [A.IsLinear k]
  [IsLocallyAdditive M] [IsLocallyAdditive (LinearModuleEnd k A)]
  {K : Type} [Group K] [Fintype K] (D : ModuleMergeData k K A)
  (hm : ∀ {g h u : K} (p : g * h = u) (X : M), IsEquivalence ((D.m p).trans.app X))
  (S : FamilyDirectSum D.part)
  (e : D.toModuleMerge.forgetModule ⟶ D.toModuleMerge.forgetModule.comp S.pt.1)
  (η : ∀ f, e ≫ preTransformation D.toModuleMerge.forgetModule (S.π f).hom ≅
    D.toModuleMerge.ptTransformation f)
  (hD : D.toMergeData.Defect fun _ _ _ _ ↦ (1 : k))

/-- **The unit of induction**: the given transformation, lifted to equivariant objects. -/
def inductionUnit :
    ModuleTwoFunctor.id D.toModuleMerge.equivariantModule ⟶
      D.toModuleMerge.forgetModule.comp (D.inductionLift hm S hD).lift :=
  ModuleMerge.liftTransformation e (D.unitSquare hm S e η)
    (fun X ↦ D.mem_unitSquare hm S e η hD X)
    (fun x h ↦ D.isCompat_unitSquare hm S e η x h)
    (fun c X ↦ D.isCompat_comparison hm S e η hD c X)

end HigherFusion.Reduction.ModuleMergeData
