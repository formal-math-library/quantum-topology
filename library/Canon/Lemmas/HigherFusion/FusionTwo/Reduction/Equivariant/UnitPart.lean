/-
The module 2-functor at the unit of a weak action by invertible module 2-functors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.BiadjointDual
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Induction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.InvertibleGroup

/-!
# The unit of a weak action

* `HigherFusion.Reduction.ModuleMergeData.exists_unitPart`: an invertible module 2-functor at the
  unit of the group is equivalent to the identity.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory MonoidalCategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.ModuleMergeData

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {K : Type} [Group K] (D : ModuleMergeData k K A)

/-- **The 2-functor at the unit is equivalent to the identity** when it is invertible and its
square merges into it by equivalences. -/
theorem exists_unitPart
    (hm : ∀ {g h u : K} (p : g * h = u) (X : M), IsEquivalence ((D.m p).trans.app X))
    {G : LinearModuleEnd k A}
    (hG : Equivalent (LinearModuleEnd k A)
      ((LinearModuleEnd.monoidal k A).tensorObj G (D.part 1))
      (LinearModuleEnd.monoidal k A).tensorUnit.unit) :
    ∃ j : ModuleTwoFunctor.id A ⟶ D.φ 1, ∀ m, IsEquivalence (j.trans.app m) := by
  let _ := Bicategory.Ho.monoidalCategory (LinearModuleEnd.monoidal k A)
  let x : Skeleton (Bicategory.Ho (LinearModuleEnd k A)) := toSkeleton ⟨D.part 1⟩
  let y : Skeleton (Bicategory.Ho (LinearModuleEnd k A)) := toSkeleton ⟨G⟩
  have h₁ : y * x = 1 := by
    obtain ⟨e⟩ := nonempty_iso_of_equivalent hG
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact _root_.Quotient.sound ⟨e⟩
  have h₂ : x * x = x := by
    obtain ⟨e⟩ := nonempty_iso_of_equivalent
      (show Equivalent (LinearModuleEnd k A)
          ((LinearModuleEnd.monoidal k A).tensorObj (D.part 1) (D.part 1)) (D.part 1) from
        ⟨D.partMul (one_mul 1 : (1 : K) * 1 = 1),
          LinearModuleEnd.isEquivalence_of_app _ fun X ↦ hm _ X⟩)
    rw [← Skeleton.toSkeleton_tensorObj]
    exact _root_.Quotient.sound ⟨e⟩
  have h₃ : x = 1 := by rw [← one_mul x, ← h₁, mul_assoc, h₂]
  obtain ⟨e⟩ : Nonempty ((⟨(LinearModuleEnd.monoidal k A).tensorUnit.unit⟩ :
      Bicategory.Ho (LinearModuleEnd k A)) ≅ ⟨D.part 1⟩) := by
    rw [Skeleton.one_eq] at h₃
    exact _root_.Quotient.exact h₃.symm
  obtain ⟨f, hf⟩ := equivalent_of_iso e
  exact ⟨f.hom, fun m ↦ isEquivalence_app hf m⟩

end HigherFusion.Reduction.ModuleMergeData

end
