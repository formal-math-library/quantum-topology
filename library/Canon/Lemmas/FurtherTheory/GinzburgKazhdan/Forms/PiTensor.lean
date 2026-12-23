/-
Full modules under tensor products of finite families.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Closure
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Tensor products of families

The tensor product over `O` of a finite family of full modules is full, if `O` itself is.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.splitFactor O A a`: one factor of a tensor product split off.

## Main results

* `WeightSystem.IsFull.piTensorProduct`: the statement above.
-/

noncomputable section

open TensorProduct

namespace FurtherTheory.GinzburgKazhdan

open scoped Classical in
/-- A tensor product of a family as the tensor product of one factor with all others. -/
def splitFactor (O : Type*) {γ : Type*} [CommRing O] (A : γ → Type*) [∀ a, AddCommGroup (A a)]
    [∀ a, Module O (A a)] (a : γ) :
    (⨂[O] b, A b) ≃ₗ[O] A a ⊗[O] (⨂[O] b : {b // b ≠ a}, A b) :=
  PiTensorProduct.reindex O A (Equiv.sumCompl (· = a)).symm ≪≫ₗ
    (PiTensorProduct.tmulEquivDep O fun b ↦ A (Equiv.sumCompl (· = a) b)).symm ≪≫ₗ
      TensorProduct.congr (PiTensorProduct.subsingletonEquiv (⟨a, rfl⟩ : {b // b = a}))
        (LinearEquiv.refl O _)

namespace WeightSystem

variable {R H O W L : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O] [Algebra R O]
  [Group W] [MulSemiringAction W H] [SMulCommClass W R H] [Fintype W] [LinearOrder L]
  [LocallyFiniteOrderBot L] [IsDomain H] {S : WeightSystem R H O W L} {γ : Type*} {A : γ → Type*}
  [∀ a, AddCommGroup (A a)] [∀ a, Module R (A a)] [∀ a, Module O (A a)]
  [∀ a, IsScalarTower R O (A a)]

/-- Tensor products of finite families of full modules are full. -/
theorem IsFull.piTensorProduct [FaithfulSMul R H] [Algebra.IsInvariant R H W] [Finite γ]
    (hO : S.IsFull O) (h : ∀ a, S.IsFull (A a)) : S.IsFull (⨂[O] a, A a) := by
  induction hn : Nat.card γ using Nat.strong_induction_on generalizing γ with
  | _ n ih =>
  rcases isEmpty_or_nonempty γ with hγ | ⟨⟨a⟩⟩
  · exact hO.of_comp_eq_id (PiTensorProduct.isEmptyEquiv γ).toLinearMap
      (PiTensorProduct.isEmptyEquiv γ).symm.toLinearMap
      (LinearMap.ext fun t ↦ (PiTensorProduct.isEmptyEquiv γ).symm_apply_apply t)
  · exact ((h a).tensor (ih _ (hn ▸ Finite.card_subtype_lt (not_not_intro rfl))
      (fun b : {b // b ≠ a} ↦ h b) rfl)).of_comp_eq_id (splitFactor O A a).toLinearMap
      (splitFactor O A a).symm.toLinearMap
      (LinearMap.ext fun t ↦ (splitFactor O A a).symm_apply_apply t)

end WeightSystem

end FurtherTheory.GinzburgKazhdan
