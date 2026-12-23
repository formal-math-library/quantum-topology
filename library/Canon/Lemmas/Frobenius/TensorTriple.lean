/-
Tensor products of symmetric Frobenius algebras.
-/
import Canon.Frobenius.Triple
import Canon.Lemmas.Algebra.SemisimpleTensorPerfect

/-!
# Tensor products of symmetric Frobenius algebras

The tensor product of two Frobenius algebras `(A, ε, e)` and `(B, ε', e')` over a commutative ring
is a Frobenius algebra with the form `a ⊗ b ↦ ε a * ε' b` and the element `e ⊗ e'`, in which the two
middle factors are exchanged. It is symmetric if both are.

## Main results

* `Frobenius.IsFrobeniusTriple.tensor`, `Frobenius.IsSymmetricFrobeniusTriple.tensor`
* `Frobenius.tensor_form_assoc`, `Frobenius.tensor_form_lid`, `Frobenius.tensor_form_rid`,
  `Frobenius.tensor_form_comm`: the canonical isomorphisms respect the forms.
-/

open scoped TensorProduct

namespace Frobenius

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {ε : A →ₗ[k] k} {ε' : B →ₗ[k] k}

/-- The contraction of a tensor product in the first factors. -/
theorem lid_rTensor_tensorTensorTensorComm (e : A ⊗[k] A) (e' : B ⊗[k] B) :
    TensorProduct.lid k (A ⊗[k] B)
        ((LinearMap.mul' k k ∘ₗ TensorProduct.map ε ε').rTensor (A ⊗[k] B)
          (Algebra.TensorProduct.tensorTensorTensorComm k k k k A A B B (e ⊗ₜ[k] e'))) =
      TensorProduct.lid k A (ε.rTensor A e) ⊗ₜ[k] TensorProduct.lid k B (ε'.rTensor B e') := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul x y =>
    induction e' using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
    | tmul s t => simp [← TensorProduct.smul_tmul', smul_smul, mul_comm]

/-- The contraction of a tensor product in the second factors. -/
theorem rid_lTensor_tensorTensorTensorComm (e : A ⊗[k] A) (e' : B ⊗[k] B) :
    TensorProduct.rid k (A ⊗[k] B)
        ((LinearMap.mul' k k ∘ₗ TensorProduct.map ε ε').lTensor (A ⊗[k] B)
          (Algebra.TensorProduct.tensorTensorTensorComm k k k k A A B B (e ⊗ₜ[k] e'))) =
      TensorProduct.rid k A (ε.lTensor A e) ⊗ₜ[k] TensorProduct.rid k B (ε'.lTensor B e') := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul x y =>
    induction e' using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
    | tmul s t => simp [← TensorProduct.smul_tmul', smul_smul, mul_comm]

variable {e : A ⊗[k] A} {e' : B ⊗[k] B}

/-- The tensor product of two Frobenius algebras is one. -/
theorem IsFrobeniusTriple.tensor (h : IsFrobeniusTriple ε e) (h' : IsFrobeniusTriple ε' e') :
    IsFrobeniusTriple (LinearMap.mul' k k ∘ₗ TensorProduct.map ε ε')
      (Algebra.TensorProduct.tensorTensorTensorComm k k k k A A B B (e ⊗ₜ[k] e')) where
  central := h.central.tensor h'.central
  counit_rTensor := by
    rw [lid_rTensor_tensorTensorTensorComm, h.counit_rTensor, h'.counit_rTensor]
    rfl
  counit_lTensor := by
    rw [rid_lTensor_tensorTensorTensorComm, h.counit_lTensor, h'.counit_lTensor]
    rfl

/-- The tensor product of two symmetric forms is symmetric. -/
theorem tensor_form_mul_comm (h : ∀ x y, ε (x * y) = ε (y * x))
    (h' : ∀ x y, ε' (x * y) = ε' (y * x)) (x y : A ⊗[k] B) :
    (LinearMap.mul' k k ∘ₗ TensorProduct.map ε ε') (x * y) =
      (LinearMap.mul' k k ∘ₗ TensorProduct.map ε ε') (y * x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, mul_add, map_add, h₁, h₂]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [add_mul, mul_add, map_add, h₁, h₂]
    | tmul a' b' => simp [h a a', h' b b']

/-- The tensor product of two symmetric Frobenius algebras is one. -/
theorem IsSymmetricFrobeniusTriple.tensor (h : IsSymmetricFrobeniusTriple ε e)
    (h' : IsSymmetricFrobeniusTriple ε' e') :
    IsSymmetricFrobeniusTriple (LinearMap.mul' k k ∘ₗ TensorProduct.map ε ε')
      (Algebra.TensorProduct.tensorTensorTensorComm k k k k A A B B (e ⊗ₜ[k] e')) :=
  ⟨h.frobenius.tensor h'.frobenius, tensor_form_mul_comm h.symmetric h'.symmetric⟩

section

variable (ε ε')

/-- The tensor product of three forms does not depend on the bracketing. -/
theorem tensor_form_assoc {C : Type*} [Ring C] [Algebra k C] (ε'' : C →ₗ[k] k)
    (x : (A ⊗[k] B) ⊗[k] C) :
    (LinearMap.mul' k k ∘ₗ TensorProduct.map ε (LinearMap.mul' k k ∘ₗ TensorProduct.map ε' ε''))
        (Algebra.TensorProduct.assoc k k k A B C x) =
      (LinearMap.mul' k k ∘ₗ TensorProduct.map (LinearMap.mul' k k ∘ₗ TensorProduct.map ε ε') ε'')
        x :=
  LinearMap.congr_fun (f := (LinearMap.mul' k k ∘ₗ TensorProduct.map ε
      (LinearMap.mul' k k ∘ₗ TensorProduct.map ε' ε'')) ∘ₗ
        (TensorProduct.assoc k A B C).toLinearMap)
    (TensorProduct.ext_threefold fun a b c => by simp [mul_assoc]) x

/-- The tensor product with the form of the ground ring on the left. -/
theorem tensor_form_lid (x : k ⊗[k] A) : ε (Algebra.TensorProduct.lid k A x) =
    (LinearMap.mul' k k ∘ₗ TensorProduct.map LinearMap.id ε) x :=
  LinearMap.congr_fun (f := ε ∘ₗ (TensorProduct.lid k A).toLinearMap)
    (TensorProduct.ext' fun r a => by simp) x

/-- The tensor product with the form of the ground ring on the right. -/
theorem tensor_form_rid (x : A ⊗[k] k) : ε (Algebra.TensorProduct.rid k k A x) =
    (LinearMap.mul' k k ∘ₗ TensorProduct.map ε LinearMap.id) x :=
  LinearMap.congr_fun (f := ε ∘ₗ (TensorProduct.rid k A).toLinearMap)
    (TensorProduct.ext' fun a r => by simp [mul_comm]) x

/-- The tensor product of two forms in the other order. -/
theorem tensor_form_comm (x : A ⊗[k] B) :
    (LinearMap.mul' k k ∘ₗ TensorProduct.map ε' ε) (Algebra.TensorProduct.comm k A B x) =
      (LinearMap.mul' k k ∘ₗ TensorProduct.map ε ε') x :=
  LinearMap.congr_fun (f := (LinearMap.mul' k k ∘ₗ TensorProduct.map ε' ε) ∘ₗ
      (TensorProduct.comm k A B).toLinearMap)
    (TensorProduct.ext' fun a b => by simp [mul_comm]) x

end

end Frobenius
