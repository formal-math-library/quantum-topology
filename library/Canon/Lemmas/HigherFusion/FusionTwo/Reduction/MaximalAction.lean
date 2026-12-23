/-
A finite group acting on a module 2-category with free retraction through all simple endofunctors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.ConnectedAlgebra
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.AlgAnisotropy
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DualFusion
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Duals
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Cover

/-!
# The action of the simple endofunctors on the module of a largest algebra

A fusion 2-category acts on the augmented objects over a largest connected étale algebra of the
endomorphisms of its unit; this module has a free retraction with adjoints, and a finite group
acts on it coherently through all simple module endofunctors.

* `HigherFusion.Reduction.exists_freeRetraction_moduleMergeData`: the statement.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

open ModuleTwoFunctor

variable {C : Type u} [Bicategory.{w, v} C] {k : Type w₀} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k C]
  {MC : MonoidalBicategory C} (hC : IsFusionTwoCategory k MC)

include hC in
/-- **A fusion 2-category acts on a module with free retraction on which a finite group acts
through all simple endofunctors.** -/
theorem exists_freeRetraction_moduleMergeData :
    ∃ (N : Type (max u w)) (_ : Bicategory.{w, v} N) (_ : ∀ a b : N, Preadditive (a ⟶ b))
      (_ : ∀ a b : N, CategoryTheory.Linear k (a ⟶ b)) (_ : LocallyLinear k N) (AN : ModuleTwoCategory MC N)
      (_ : AN.IsLinear k) (R : FreeRetraction k AN) (J : N) (K : Type) (_ : Group K) (_ : Finite K)
      (D : ModuleMergeData k K AN),
      IsFiniteSemisimpleTwoCategory N k ∧ AN.IsIndecomposable ∧
      HasAdjoints R.sect ∧ HasAdjoints R.retr ∧
      (∃ u : ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) ⟶ R.free.comp R.forget,
        IsBiadjunction (F := R.free) (G := R.forget) u R.retr) ∧
      IsFusionTwoCategory k (LinearModuleEnd.monoidal k AN) ∧ Simple (𝟙 J) ∧
      (∀ m : N, ¬ IsZero (𝟙 m) → ∃ (c : C) (f : AN.actObj c J ⟶ m), ¬ IsZero f) ∧
      Nonempty (PointRetraction J (R.free.obj MC.tensorUnit.unit)) ∧
      D.toMergeData.Defect (fun _ _ _ _ ↦ (1 : k)) ∧
      (∀ {g h u : K} (p : g * h = u) (X : N), IsEquivalence ((D.m p).trans.app X)) ∧
      (∀ g, ∃ G : LinearModuleEnd k AN,
        Equivalent (LinearModuleEnd k AN)
            ((LinearModuleEnd.monoidal k AN).tensorObj G ⟨D.φ g, D.linear g⟩)
            (LinearModuleEnd.monoidal k AN).tensorUnit.unit ∧
          Equivalent (LinearModuleEnd k AN)
            ((LinearModuleEnd.monoidal k AN).tensorObj ⟨D.φ g, D.linear g⟩ G)
            (LinearModuleEnd.monoidal k AN).tensorUnit.unit) ∧
      ∀ F : LinearModuleEnd k AN, Simple (𝟙 F) →
        ∃ g, Equivalent (LinearModuleEnd k AN) F ⟨D.φ g, D.linear g⟩ := by
  obtain ⟨θ, A, hMA, hA, hmax, hN, hlin, hind⟩ := exists_maximal_algModule hC
  obtain ⟨z, Sp, R, hJ, hgen, hfree, hforget, hs, hr, hu⟩ :=
    exists_freeRetraction_alg hC θ A hA
  let AN := algModule MC (monadMul A) (monadUnit A)
  let J := freeAlg MC.tensorUnit (monadMul A) (monadUnit A) Sp θ (endSwap_monadMul θ A hA)
  have : Simple (𝟙 J) := hJ
  have hD := R.isFusionTwoCategory_linearEnd (J := J) hN hs hr hgen
    (R.exists_dualPairs_linearEnd hC.isLinear hC.isFiniteSemisimpleTwoCategory.hasAdjoints hr hu
      (fun x => hC.exists_rightDual x) hN hs)
  have := R.locallyLinear_linearEnd hN.isFiniteSemisimple
  have hpt : Nonempty (PointRetraction J (R.free.obj MC.tensorUnit.unit)) := by
    rw [hfree]
    exact nonempty_pointRetraction_unit AN J
  obtain ⟨K, _, _, D, h₁, h₂, h₃, h₄⟩ := exists_moduleMergeData (J := J) hN hgen hD fun F hF ↦
    let ⟨G, _, h⟩ := exists_inverse_dual_algModule hC θ A hA hmax Sp hD R hforget hpt F
    ⟨G, h⟩
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance,
    AN, hlin, R, J, K, inferInstance, inferInstance, D,
    hN, hind, hs, hr, hu, hD, hJ, hgen, hpt, h₁, h₂, h₃, h₄⟩

end HigherFusion.Reduction

end
