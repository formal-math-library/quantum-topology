import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Two algebras acting on a matrix

One algebra acts from the left and the other, reversed, from the right.

## Main definitions

* `FurtherTheory.Webster.sandwich`: the action on a matrix.
* `FurtherTheory.Webster.sandwichKernel`: the elements that kill it, a left ideal.
-/

namespace FurtherTheory.Webster

open MulOpposite
open scoped TensorProduct

variable {k A B R m n : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring R]
  [Algebra k R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (φ : A →ₐ[k] Matrix m m R)
  (ψ : B →ₐ[k] (Matrix n n R)ᵐᵒᵖ) (M : Matrix m n R)

/-- Two algebras acting on a matrix from the left and, reversed, from the right. -/
noncomputable def sandwich : A ⊗[k] B →ₗ[k] Matrix m n R :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a b => φ a * M * unop (ψ b))
    (fun a a' b => by rw [map_add, Matrix.add_mul, Matrix.add_mul])
    (fun c a b => by rw [map_smul, Matrix.smul_mul, Matrix.smul_mul])
    (fun a b b' => by rw [map_add, unop_add, Matrix.mul_add])
    (fun c a b => by rw [map_smul, unop_smul, Matrix.mul_smul]))

/-- The action of a pair. -/
theorem sandwich_tmul (a : A) (b : B) : sandwich φ ψ M (a ⊗ₜ b) = φ a * M * unop (ψ b) :=
  TensorProduct.lift.tmul _ _

/-- A further pair acts from outside. -/
theorem sandwich_tmul_mul (a : A) (b : B) (t : A ⊗[k] B) :
    sandwich φ ψ M (a ⊗ₜ b * t) = φ a * sandwich φ ψ M t * unop (ψ b) := by
  induction t with
  | zero => rw [mul_zero, map_zero, Matrix.mul_zero, Matrix.zero_mul]
  | tmul a' b' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, sandwich_tmul, sandwich_tmul, map_mul, map_mul,
      unop_mul]
    simp only [← Matrix.mul_assoc]
  | add t t' h h' => rw [mul_add, map_add, h, h', map_add, Matrix.mul_add, Matrix.add_mul]

/-- The elements that kill the matrix. -/
noncomputable def sandwichKernel : Ideal (A ⊗[k] B) where
  carrier := {t | sandwich φ ψ M t = 0}
  add_mem' h h' := (map_add _ _ _).trans ((congrArg₂ _ h h').trans (add_zero _))
  zero_mem' := map_zero _
  smul_mem' r t h := by
    show sandwich φ ψ M (r * t) = 0
    induction r with
    | zero => rw [zero_mul, map_zero]
    | tmul a b =>
      rw [sandwich_tmul_mul, show sandwich φ ψ M t = 0 from h, Matrix.mul_zero, Matrix.zero_mul]
    | add r r' h h' => rw [add_mul, map_add, h, h', add_zero]

end FurtherTheory.Webster
