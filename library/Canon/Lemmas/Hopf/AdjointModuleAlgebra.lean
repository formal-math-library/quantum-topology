/-
The adjoint action of a Hopf algebra on itself respects products.
-/
import Canon.Lemmas.Hopf.Adjoint
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# The adjoint action makes a Hopf algebra a module algebra over itself

Writing `x ▷ y` for `Hopf.adjoint R x y = ∑ x₁ * y * S x₂`:

* `x ▷ (y * z) = ∑ (x₁ ▷ y) * (x₂ ▷ z)` (`Hopf.adjoint_mul_right`).

The proof runs in the convolution algebra of linear maps `A → A`: there `· ▷ y` is the product of
right multiplication by `y` with the antipode, right multiplication by `y` is the product of the
identity with `x ↦ ε x • y`, and the antipode is inverse to the identity.
-/

open HopfAlgebra Coalgebra WithConv
open scoped TensorProduct

namespace Hopf

variable {R : Type*} {A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

variable (R) in
/-- The linear map `x ↦ ε x • y`, an element of the convolution algebra of linear maps `A → A`. -/
noncomputable def counitSMul (y : A) : WithConv (A →ₗ[R] A) :=
  toConv (LinearMap.toSpanSingleton R A y ∘ₗ counit)

/-- The value of `x ↦ ε x • y`. -/
theorem counitSMul_apply (y x : A) : counitSMul R y x = counit (R := R) x • y := rfl

/-- The maps `x ↦ ε x • y` multiply like the elements `y`. -/
theorem counitSMul_mul (y z : A) : counitSMul R y * counitSMul R z = counitSMul R (y * z) := by
  ext x
  have h := congrArg (counit (R := R)) (sum_counit_smul (ℛ R x))
  simp only [map_sum, map_smul, smul_eq_mul] at h
  change (counitSMul R y * counitSMul R z) x = counitSMul R (y * z) x
  rw [(ℛ R x).convMul_apply]
  simp only [counitSMul_apply, smul_mul_smul_comm]
  rw [← Finset.sum_smul, h]

/-- Right multiplication by `y` is the convolution product of the identity with
`x ↦ ε x • y`. -/
theorem toConv_mulRight (y : A) :
    toConv (LinearMap.mulRight R y) = toConv LinearMap.id * counitSMul R y := by
  ext x
  have h := congrArg (TensorProduct.lift (LinearMap.lsmul R A).flip) (sum_tmul_counit_eq (ℛ R x))
  simp only [map_sum, TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.lsmul_apply,
    one_smul] at h
  change x * y = (toConv (LinearMap.id : A →ₗ[R] A) * counitSMul R y) x
  rw [(ℛ R x).convMul_apply]
  simp only [counitSMul_apply, mul_smul_comm]
  conv_lhs => rw [← h, Finset.sum_mul]
  simp only [smul_mul_assoc]
  rfl

/-- The adjoint action on `y` is the convolution product of right multiplication by `y` with the
antipode. -/
theorem toConv_adjoint_flip (y : A) :
    toConv ((adjoint R).flip y) = toConv (LinearMap.mulRight R y) * toConv (antipode R) := by
  ext x
  rfl

/-- The adjoint action respects products: `x ▷ (y * z) = ∑ (x₁ ▷ y) * (x₂ ▷ z)`, for a
representation `∑ x₁ ⊗ x₂` of the coproduct of `x`. -/
theorem adjoint_mul_right (x y z : A) :
    adjoint R x (y * z) =
      ∑ i ∈ (ℛ R x).index, adjoint R ((ℛ R x).left i) y * adjoint R ((ℛ R x).right i) z := by
  have h : toConv ((adjoint R).flip (y * z)) =
      toConv ((adjoint R).flip y) * toConv ((adjoint R).flip z) := by
    rw [toConv_adjoint_flip, toConv_adjoint_flip, toConv_adjoint_flip, toConv_mulRight,
      toConv_mulRight, toConv_mulRight, ← counitSMul_mul]
    calc toConv LinearMap.id * (counitSMul R y * counitSMul R z) * toConv (antipode R)
        = toConv LinearMap.id * counitSMul R y * 1 * (counitSMul R z * toConv (antipode R)) := by
          rw [mul_one, mul_assoc, mul_assoc, mul_assoc]
      _ = toConv LinearMap.id * counitSMul R y * toConv (antipode R) *
            (toConv LinearMap.id * counitSMul R z * toConv (antipode R)) := by
          rw [← LinearMap.antipode_mul_id]
          simp only [mul_assoc]
  have h' := congrArg (fun f : WithConv (A →ₗ[R] A) => f x) h
  simp only at h'
  rw [(ℛ R x).convMul_apply] at h'
  exact h'

end Hopf
