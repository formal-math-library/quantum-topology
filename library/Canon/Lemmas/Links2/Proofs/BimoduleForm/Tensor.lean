import Canon.Lemmas.Subfactor.InnerProductBimoduleTensor
import Canon.Published2.BimoduleForm.Tensor

/-!
# Tensor products of bimodules with inner products

The inner products of the unit bimodule and of tensor products that the proofs use are the official
ones.

## Main results

* `Published2.Links.BimoduleForm.unit_eq`: the inner product of the algebra as a bimodule.
* `Published2.Links.BimoduleForm.tensor_eq`: the inner product of a tensor product.
-/

open TensorProduct Subfactor

universe u

namespace Published2.Links.BimoduleForm

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}

variable (A) in
/-- **The inner product of the algebra**, as a bimodule over itself, is the official one. -/
theorem unit_eq : BimodPairing.unit A = BimoduleForm.unit A :=
  rfl

/-- **The inner product of a tensor product** of bimodules is the official one. -/
theorem tensor_eq (φ : BimodPairing X) (ψ : BimodPairing Y) :
    BimodPairing.tensor φ ψ = BimoduleForm.tensor φ ψ := by
  have h := BimoduleForm.existsUnique_tensor φ ψ
  exact h.unique (fun x y x' y' ↦ BimodPairing.tensor_tmul φ ψ x x' y y')
    (Classical.choose_spec h.exists)

end Published2.Links.BimoduleForm
