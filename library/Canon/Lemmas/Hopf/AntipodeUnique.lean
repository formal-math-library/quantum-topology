/-
Uniqueness of the antipode of a bialgebra.
-/
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Uniqueness of the antipode

A bialgebra has at most one antipode: a left inverse of the identity for the convolution product
equals any right inverse (`Hopf.antipode_unique`).  Hence a Hopf algebra structure is determined
by its underlying bialgebra structure (`Hopf.hopfAlgebra_ext`).
-/

open scoped TensorProduct
open WithConv

namespace Hopf

variable {R A : Type*} [CommSemiring R] [Semiring A]

/-- The antipode of a bialgebra is unique: a linear map satisfying the left antipode identity
equals any linear map satisfying the right antipode identity. -/
theorem antipode_unique [Bialgebra R A] {S₁ S₂ : A →ₗ[R] A}
    (h₁ : LinearMap.mul' R A ∘ₗ S₁.rTensor A ∘ₗ Coalgebra.comul =
      Algebra.linearMap R A ∘ₗ Coalgebra.counit)
    (h₂ : LinearMap.mul' R A ∘ₗ S₂.lTensor A ∘ₗ Coalgebra.comul =
      Algebra.linearMap R A ∘ₗ Coalgebra.counit) : S₁ = S₂ := by
  have e₁ : toConv S₁ * toConv (LinearMap.id : A →ₗ[R] A) = 1 := by
    apply WithConv.ofConv_injective
    simpa [LinearMap.convMul_def, LinearMap.convOne_def, LinearMap.rTensor] using h₁
  have e₂ : toConv (LinearMap.id : A →ₗ[R] A) * toConv S₂ = 1 := by
    apply WithConv.ofConv_injective
    simpa [LinearMap.convMul_def, LinearMap.convOne_def, LinearMap.lTensor] using h₂
  exact WithConv.toConv_injective (left_inv_eq_right_inv e₁ e₂)

/-- Two Hopf algebra structures with the same underlying bialgebra structure are equal. -/
theorem hopfAlgebra_ext {H₁ H₂ : HopfAlgebra R A} (h : H₁.toBialgebra = H₂.toBialgebra) :
    H₁ = H₂ := by
  cases H₁ with | @mk s₁ l₁ r₁ =>
  cases H₂ with | @mk s₂ l₂ r₂ =>
  cases s₁ with | @mk B₁ S₁ =>
  cases s₂ with | @mk B₂ S₂ =>
  have hB : B₁ = B₂ := h
  subst hB
  have hS : S₁ = S₂ := antipode_unique l₁ r₂
  subst hS
  rfl

end Hopf
