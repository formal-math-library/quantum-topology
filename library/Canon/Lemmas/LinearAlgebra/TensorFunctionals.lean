/-
Functionals on a tensor product.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Functionals on a tensor product

## Main results

* `Module.eq_of_forall_mul'_map_eq`: over a field, the products of functionals on the two factors
  separate the elements of a tensor product.
-/

open scoped TensorProduct

/-- Products of functionals separate the elements of a tensor product over a field. -/
theorem Module.eq_of_forall_mul'_map_eq {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s t : V ⊗[k] W}
    (h : ∀ (f : V →ₗ[k] k) (g : W →ₗ[k] k), LinearMap.mul' k k (TensorProduct.map f g s) =
      LinearMap.mul' k k (TensorProduct.map f g t)) : s = t := by
  let b := Module.Basis.ofVectorSpace k V
  let c := Module.Basis.ofVectorSpace k W
  refine (b.tensorProduct c).repr.injective (Finsupp.ext fun ⟨i, j⟩ => ?_)
  have key : ∀ z : V ⊗[k] W, (b.tensorProduct c).repr z (i, j) =
      LinearMap.mul' k k (TensorProduct.map (b.coord i) (c.coord j) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp [mul_comm]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  rw [key, key, h]
