/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Trace

/-!
# The trace of a zigzag

Let a tensor `C` in `P ⊗ Q` and a linear form `E` on `Q ⊗ P` satisfy the zigzag identity up to a
number `z`: contracting `C ⊗ u` with `E` gives `z u`.  Then the value of `E` at `C` with its factors
exchanged is `z` times the dimension of `P`.
-/

open scoped TensorProduct

namespace TensorProduct

variable {K P Q : Type*} [Field K] [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]

/-- The value of a linear form at a tensor with its factors exchanged is the trace of the zigzag. -/
theorem trace_zigzag [FiniteDimensional K P] (C : P ⊗[K] Q) (E : Q ⊗[K] P →ₗ[K] K) :
    LinearMap.trace K P ((TensorProduct.rid K P).toLinearMap ∘ₗ E.lTensor P ∘ₗ
      (TensorProduct.assoc K P Q P).toLinearMap ∘ₗ TensorProduct.mk K (P ⊗[K] Q) P C) =
        E (TensorProduct.comm K P Q C) := by
  induction C with
  | zero => simp
  | add C C' h h' => simp only [map_add, LinearMap.comp_add, h, h']
  | tmul p q =>
    rw [comm_tmul]
    refine Eq.trans (congrArg _ (LinearMap.ext fun u => ?_))
      (LinearMap.trace_smulRight (E ∘ₗ TensorProduct.mk K Q P q) p)
    simp

/-- If `E` contracts `C ⊗ u` to `z u` for all `u`, its value at `C` with the factors exchanged is
`z` times the dimension. -/
theorem apply_comm_eq_mul_finrank [FiniteDimensional K P] (C : P ⊗[K] Q) (E : Q ⊗[K] P →ₗ[K] K)
    (z : K) (h : ∀ u : P,
      TensorProduct.rid K P (E.lTensor P (TensorProduct.assoc K P Q P (C ⊗ₜ[K] u))) = z • u) :
    E (TensorProduct.comm K P Q C) = z * Module.finrank K P := by
  rw [← trace_zigzag, show _ ∘ₗ _ = z • LinearMap.id (M := P) from LinearMap.ext h, map_smul,
    LinearMap.trace_id, smul_eq_mul]

end TensorProduct
