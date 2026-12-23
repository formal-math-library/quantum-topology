/-
Tensor products of two modules over the Borel algebra.
-/
import Canon.Lemmas.QuantumAffine.CategoryO.TensorList

/-!
# Tensor products of two modules over the Borel algebra

The proofs on category `O` of the Borel algebra of a quantum affine algebra present the tensor
product of two modules by a linear isomorphism `M ⊗ N ≃ T`, with
`QuantumGroup.QuantumAffine.CategoryO.IsBinaryTensor` as the condition on the actions. The official
tensor product of a family, `QuantumGroup.QuantumAffine.Borel.IsTensorProduct`, is the same notion
for families of two modules, for all modules, all Cartan data and all `q ≠ 0`.

## Main statements

* `Published2.Links.BinaryTensor.isTensorProduct_iff`: the two notions agree.
-/

open Module TensorProduct PiTensorProduct
open scoped ModuleCat
open QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.BinaryTensor

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- **Tensor products of two modules.** A module `T` over the Borel algebra is the official tensor
product of the family of two modules `M 0` and `M 1` exactly when some linear isomorphism
`M 0 ⊗ M 1 ≃ T` satisfies the condition `IsBinaryTensor` of the proofs. -/
theorem isTensorProduct_iff {M : Fin 2 → ModuleCat.{0} (borel C q)}
    {T : ModuleCat.{0} (borel C q)} :
    Borel.IsTensorProduct C q M T ↔
      ∃ e : (M 0 : Type) ⊗[ℂ] (M 1 : Type) ≃ₗ[ℂ] (T : Type), CategoryO.IsBinaryTensor C q e := by
  refine ⟨fun h => CategoryO.exists_isBinaryTensor h
    (CategoryO.isTensorProduct_one fun r : Fin 1 => M r.succ), fun ⟨e, he⟩ => ?_⟩
  let φ : (⨂[ℂ] r, (M r : Type)) ≃ₗ[ℂ] (T : Type) :=
    ((Loop.piConsEquiv fun r => (M r : Type)).symm.trans
      (TensorProduct.congr (LinearEquiv.refl ℂ (M 0 : Type))
        (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun r : Fin 1 => (M r.succ : Type))
          (0 : Fin 1)))).trans e
  have hφ : ∀ v : (r : Fin 2) → M r, φ (tprod ℂ v) = e (v 0 ⊗ₜ v 1) := fun v => by
    simp [φ, Loop.piConsEquiv_symm_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]
  refine ⟨φ, fun v => ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩⟩
  · rw [hφ, hφ, he.k]
  · rw [hφ, he.raising, Fin.sum_univ_two, hφ, hφ]
    simp
  · rw [hφ, Fin.sum_univ_two, hφ, hφ]
    exact (he.eZero l j h _ _).trans (by simp; rfl)

end Published2.Links.BinaryTensor
