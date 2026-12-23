/-
A module 2-category with connected fusion dual for every fusion 2-category.
-/
import Canon.HigherFusion.FusionTwo.MoritaEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceRefl
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Dual
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.DualConnected
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MaximalAction

/-!
# Connected duals

Every fusion 2-category acts indecomposably on a finite semisimple 2-category, the equivariant
objects of the finite group action on the module of a largest algebra, with a connected fusion
2-category as dual; so it is Morita equivalent to a connected one.

* `HigherFusion.Reduction.exists_connected_dual_of_freeRetraction`,
  `HigherFusion.Reduction.exists_connected_dual`: the module 2-category.
* `HigherFusion.Reduction.exists_connected_areMoritaEquivalent`: the Morita equivalence.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory Limits

noncomputable section

namespace HigherFusion.Reduction

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u₁}
  [Bicategory.{w₁, v₁} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)] {MC : MonoidalBicategory C}

/-- **A fusion 2-category has a connected fusion dual**, along a retract of a free module. -/
theorem exists_connected_dual_of_freeRetraction (hC : IsFusionTwoCategory k MC) :
    ∃ (M : Type (max u₁ v₁ w₁)) (_ : Bicategory.{w₁, max v₁ w₁} M)
      (_ : ∀ a b : M, Preadditive (a ⟶ b)) (_ : ∀ a b : M, CategoryTheory.Linear k (a ⟶ b))
      (_ : LocallyLinear k M) (A : ModuleTwoCategory MC M) (_ : A.IsLinear k),
      IsFiniteSemisimpleTwoCategory M k ∧ A.IsIndecomposable ∧ Nonempty (FreeRetraction k A) ∧
      ∃ _ : LocallyLinear k (LinearModuleEnd k A),
        IsFusionTwoCategory k (LinearModuleEnd.monoidal k A) ∧
        ∀ F : LinearModuleEnd k A, ¬ IsZero (𝟙 F) →
          ∃ f : (LinearModuleEnd.monoidal k A).tensorUnit.unit ⟶ F, ¬ IsZero f := by
  have := hC.isLinear.toLocallyLinear
  obtain ⟨N, _, _, _, _, AN, _, R, J, K, _, _, D, hN, -, hs, hr, hu, hD, hJ, hgen, -, h1, hm,
    hinv, hcov⟩ := exists_freeRetraction_moduleMergeData hC
  cases nonempty_fintype K
  have : ∀ g, (D.toModuleMerge.mergeData.T g).IsLinear k := D.linear
  let := fun a b : D.toModuleMerge.mergeData.Equivariant ↦
    MergeData.Equivariant.homPreadditive k a b
  let := fun a b : D.toModuleMerge.mergeData.Equivariant ↦
    MergeData.Equivariant.homLinear k a b
  have : LocallyLinear k D.toModuleMerge.mergeData.Equivariant :=
    MergeData.Equivariant.locallyLinear_of_locallyLinear _
  have := D.toModuleMerge.isLinear_equivariantModule k
  obtain ⟨hM, hA, hR, hlin, hdual⟩ :=
    D.isFusionTwoCategory_dual_equivariant hC hN R hs hr hu J hgen hm h1 hinv
  have := hN.hasFiniteDirectSums
  have := hD.isLinear.toLocallyLinear
  have := fun a b : N ↦ (hN.isFiniteSemisimple a b).1
  have : IsLocallyAdditive N :=
    { homBiproducts := fun a b ↦ inferInstance
      whiskerLeft_add := fun _ _ _ _ _ ↦ LocallyLinear.whiskerLeft_add (k := k) _ _ _
      add_whiskerRight := fun _ _ _ ↦ LocallyLinear.add_whiskerRight (k := k) _ _ _ }
  have := isLocallyAdditive_linearEnd k AN
  have := hD.isFiniteSemisimpleTwoCategory.hasFiniteDirectSums
  obtain ⟨S⟩ := FamilyDirectSum.exists_of_hasFiniteDirectSums (LinearModuleEnd k AN) K D.part
  obtain ⟨j, hj⟩ := D.exists_unitPart hm (hinv 1).choose_spec.1
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance,
    D.toModuleMerge.equivariantModule, inferInstance, hM, hA, hR, hlin, hdual,
    D.exists_hom_equivariant hm S h1 (Nat.cast_ne_zero.2 Fintype.card_ne_zero) j hj
      (D.exists_hom_part hD.isFiniteSemisimpleTwoCategory hcov)⟩

/-- **A fusion 2-category has a connected fusion dual.** -/
theorem exists_connected_dual (hC : IsFusionTwoCategory k MC) :
    ∃ (M : Type (max u₁ v₁ w₁)) (_ : Bicategory.{w₁, max v₁ w₁} M)
      (_ : ∀ a b : M, Preadditive (a ⟶ b)) (_ : ∀ a b : M, CategoryTheory.Linear k (a ⟶ b))
      (_ : LocallyLinear k M) (A : ModuleTwoCategory MC M) (_ : A.IsLinear k),
      IsFiniteSemisimpleTwoCategory M k ∧ A.IsIndecomposable ∧
      ∃ _ : LocallyLinear k (LinearModuleEnd k A),
        IsFusionTwoCategory k (LinearModuleEnd.monoidal k A) ∧
        ∀ F : LinearModuleEnd k A, ¬ IsZero (𝟙 F) →
          ∃ f : (LinearModuleEnd.monoidal k A).tensorUnit.unit ⟶ F, ¬ IsZero f := by
  obtain ⟨M, _, _, _, _, A, _, hM, hA, -, h⟩ := exists_connected_dual_of_freeRetraction hC
  exact ⟨M, _, _, _, _, A, _, hM, hA, h⟩

/-- **A fusion 2-category is Morita equivalent to a connected one.** -/
theorem exists_connected_areMoritaEquivalent (hC : IsFusionTwoCategory k MC) :
    ∃ (E : Type (max u₁ v₁ w₁)) (_ : Bicategory.{max u₁ v₁ w₁, max u₁ v₁ w₁} E)
      (_ : ∀ a b : E, Preadditive (a ⟶ b)) (_ : ∀ a b : E, CategoryTheory.Linear k (a ⟶ b))
      (_ : LocallyLinear k E) (ME : MonoidalBicategory E),
      AreMoritaEquivalent k MC ME ∧ IsFusionTwoCategory k ME ∧
        ∀ e : E, ¬ IsZero (𝟙 e) → ∃ f : ME.tensorUnit.unit ⟶ e, ¬ IsZero f := by
  obtain ⟨M, _, _, _, _, A, _, hM, hA, hlin, hdual, hconn⟩ := exists_connected_dual hC
  exact ⟨LinearModuleEnd k A, inferInstance, inferInstance, inferInstance, hlin,
    LinearModuleEnd.monoidal k A,
    ⟨hC, M, inferInstance, inferInstance, inferInstance, inferInstance, A, inferInstance, hM, hA,
      areMonoidallyEquivalent_refl k _⟩, hdual, hconn⟩

end HigherFusion.Reduction

end
