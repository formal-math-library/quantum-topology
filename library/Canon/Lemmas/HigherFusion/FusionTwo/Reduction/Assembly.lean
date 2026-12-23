/-
Morita reduction from a module with connected dual.
-/
import Canon.HigherFusion.FusionTwo.IsSuspension
import Canon.HigherFusion.FusionTwo.MoritaEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceRefl
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ConnectedModel

/-!
# Assembly of the Morita reduction

A fusion 2-category that acts linearly and indecomposably on a finite semisimple 2-category with
connected fusion dual is Morita equivalent to the suspension of a braided fusion category in the
universe of the field: the dual is monoidally equivalent to the module categories of a small model
of the endomorphisms of its unit, with any chosen products.

* `HigherFusion.Reduction.exists_suspension_of_connected_dual`: the assembly.
-/

universe w w₁ v₁ u₁

open CategoryTheory MonoidalCategory Bicategory TensorCat
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopIsMultifusion

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u₁}
  [Bicategory.{w₁, v₁} C] [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  {MC : MonoidalBicategory C}

/-- **A module with connected fusion dual gives a suspension Morita equivalent to `C`.** -/
theorem exists_suspension_of_connected_dual (hC : IsFusionTwoCategory k MC)
    {M : Type (max u₁ v₁ w₁)} [Bicategory.{w₁, max v₁ w₁} M]
    [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]
    (A : ModuleTwoCategory MC M) [A.IsLinear k] (hM : IsFiniteSemisimpleTwoCategory M k)
    (hA : A.IsIndecomposable) [LocallyLinear k (LinearModuleEnd k A)]
    (hD : IsFusionTwoCategory k (LinearModuleEnd.monoidal k A))
    (hconn : ∀ F : LinearModuleEnd k A, ¬ Limits.IsZero (𝟙 F) →
      ∃ f : (LinearModuleEnd.monoidal k A).tensorUnit.unit ⟶ F, ¬ Limits.IsZero f) :
    ∃ (B : Type w) (_ : Category.{w} B) (_ : Preadditive B) (_ : Linear k B)
      (_ : MonoidalCategory B) (_ : MonoidalPreadditive B) (_ : MonoidalLinear k B)
      (_ : BraidedCategory B) (_ : TensorCat.IsFusion k B)
      (D : Type (w + 1)) (_ : Bicategory.{w, w} D) (_ : ∀ a b : D, Preadditive (a ⟶ b))
      (_ : ∀ a b : D, Linear k (a ⟶ b)) (MD : MonoidalBicategory D),
      IsSuspension k B MD ∧ IsFusionTwoCategory k MD ∧ AreMoritaEquivalent k MC MD := by
  obtain ⟨B, _, _, _, _, _, _, _, _, Pr, he⟩ := exists_areMonoidallyEquivalent_products hD hconn
  obtain ⟨completion, H, i, h₁, h₂, h₃, h₄, h₅⟩ := exists_suspension_data k B Pr
  exact ⟨B, _, _, _, _, _, _, reverseBraiding B, ‹_›, _, _, _, _, Pr.monoidalBicategory,
    ⟨Pr.monoidalBicategory, completion, @DeloopingExtension.mk k _ B _ _ _ _ (reverseBraiding B)
      _ _ _ _ H i, h₄, areMonoidallyEquivalent_refl k _, h₁, h₂, h₃⟩,
    h₅, hC, M, inferInstance, inferInstance, inferInstance, inferInstance, A, inferInstance, hM,
    hA, he⟩

end HigherFusion.Reduction
