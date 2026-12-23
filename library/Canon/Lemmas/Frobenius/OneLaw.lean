/-
Over a commutative ring each of the two Frobenius laws implies the other.
-/
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.Copairing
import Mathlib.RingTheory.FiniteType

/-!
# One Frobenius law is enough

A Frobenius algebra is an algebra with a coalgebra structure that satisfies the two laws
`Δ (a * b) = (a ⊗ 1) * Δ b` and `Δ (a * b) = Δ a * (1 ⊗ b)`. Over a commutative ring each of the
two implies the other.

By the first law and the counit, `e = Δ 1 = ∑ xᵢ ⊗ yᵢ` satisfies `∑ ε(a * xᵢ) • yᵢ = a`, which is
one of the two snake relations with the form `ε (a * b)`. Then `z ↦ ε (· * z)` is a surjection onto
the dual, and `f ↦ ∑ f(xᵢ) • yᵢ` is one back. Their composite is a surjective endomorphism of a
finitely generated module, hence injective, and the other snake relation follows.

## Main results

* `Supplements.snakeRelations_of_leftContraction_eq_id`,
  `Supplements.snakeRelations_of_rightContraction_eq_id`: each snake relation implies the other.
* `Supplements.frobeniusAlgebra_of_rTensor_law`, `Supplements.frobeniusAlgebra_of_lTensor_law`:
  each Frobenius law implies the other.
-/

open scoped TensorProduct
open Coalgebra Frobenius

namespace Supplements

section Module

variable {k M : Type*} [CommRing k] [AddCommMonoid M] [Module k M]

/-- For a functional `f` and `u = ∑ pₗ ⊗ qₗ`, the form `b` applied to `x` and `∑ f(qₗ) • pₗ` is `f`
applied to the left contraction of `u` at `x`. -/
theorem apply_rid_lTensor (b : M →ₗ[k] M →ₗ[k] k) (f : M →ₗ[k] k) (u : M ⊗[k] M) (x : M) :
    b x (TensorProduct.rid k M (f.lTensor M u)) = f (leftContraction b u x) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [mul_comm]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, leftContraction_add, LinearMap.add_apply]

/-- The left contraction of `u = ∑ pₗ ⊗ qₗ` is the endomorphism attached by `dualTensorHom` to
`∑ b(·, pₗ) ⊗ qₗ`. -/
theorem dualTensorHom_flip_rTensor (b : M →ₗ[k] M →ₗ[k] k) (u : M ⊗[k] M) :
    dualTensorHom k M M (b.flip.rTensor M u) = leftContraction b u := by
  induction u using TensorProduct.induction_on with
  | zero => simp [leftContraction_zero]
  | tmul p q => ext a; simp
  | add u₁ u₂ h₁ h₂ => simp [leftContraction_add, h₁, h₂]

/-- Over a commutative ring, the snake relation `∑ b(a, xᵢ) • yᵢ = a` between a bilinear form `b`
and `e = ∑ xᵢ ⊗ yᵢ` implies the other one, `∑ b(yᵢ, a) • xᵢ = a`. -/
theorem snakeRelations_of_leftContraction_eq_id {b : M →ₗ[k] M →ₗ[k] k} {e : M ⊗[k] M}
    (he : leftContraction b e = LinearMap.id) : SnakeRelations b e := by
  have hfin : Module.Finite k M :=
    Module.Finite.of_one_mem_range_dualTensorHom ⟨_, (dualTensorHom_flip_rTensor b e).trans he⟩
  let E : (M →ₗ[k] k) →ₗ[k] M :=
    (TensorProduct.lid k M).toLinearMap ∘ₗ LinearMap.applyₗ e ∘ₗ LinearMap.rTensorHom M
  have hE (x : M) : E (b x) = x := LinearMap.congr_fun he x
  have hflip : Function.Surjective b.flip := fun f => by
    refine ⟨TensorProduct.rid k M (f.lTensor M e), LinearMap.ext fun x => ?_⟩
    rw [LinearMap.flip_apply, apply_rid_lTensor, he, LinearMap.id_apply]
  have hE' : Function.Surjective E := fun x => ⟨b x, hE x⟩
  have hinj : Function.Injective b.flip := by
    have h := OrzechProperty.injective_of_surjective_endomorphism (E ∘ₗ b.flip) (hE'.comp hflip)
    exact Function.Injective.of_comp (f := E) h
  rw [snakeRelations_iff]
  refine ⟨LinearMap.ext fun z => hinj (LinearMap.ext fun x => ?_), he⟩
  rw [LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.id_apply, ← apply_lid_rTensor]
  exact LinearMap.congr_fun (congrArg b (hE x)) z

/-- The left contraction against the flipped form of the flipped tensor is the right
contraction. -/
theorem leftContraction_flip_comm (b : M →ₗ[k] M →ₗ[k] k) (u : M ⊗[k] M) :
    leftContraction b.flip (TensorProduct.comm k M M u) = rightContraction b u := by
  induction u using TensorProduct.induction_on with
  | zero => simp [leftContraction_zero, rightContraction_zero]
  | tmul p q => ext a; simp
  | add u₁ u₂ h₁ h₂ => simp only [map_add, leftContraction_add, rightContraction_add, h₁, h₂]

/-- The right contraction against the flipped form of the flipped tensor is the left
contraction. -/
theorem rightContraction_flip_comm (b : M →ₗ[k] M →ₗ[k] k) (u : M ⊗[k] M) :
    rightContraction b.flip (TensorProduct.comm k M M u) = leftContraction b u := by
  induction u using TensorProduct.induction_on with
  | zero => simp [leftContraction_zero, rightContraction_zero]
  | tmul p q => ext a; simp
  | add u₁ u₂ h₁ h₂ => simp only [map_add, leftContraction_add, rightContraction_add, h₁, h₂]

/-- Over a commutative ring, the snake relation `∑ b(yᵢ, a) • xᵢ = a` between a bilinear form `b`
and `e = ∑ xᵢ ⊗ yᵢ` implies the other one, `∑ b(a, xᵢ) • yᵢ = a`. -/
theorem snakeRelations_of_rightContraction_eq_id {b : M →ₗ[k] M →ₗ[k] k} {e : M ⊗[k] M}
    (he : rightContraction b e = LinearMap.id) : SnakeRelations b e := by
  have h := (snakeRelations_iff _ _).1
    (snakeRelations_of_leftContraction_eq_id ((leftContraction_flip_comm b e).trans he))
  rw [snakeRelations_iff]
  exact ⟨he, (rightContraction_flip_comm b e).symm.trans h.1⟩

end Module

section Algebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Coalgebra R A]

/-- Over a commutative ring, an algebra with a coalgebra structure such that
`Δ (a * b) = (a ⊗ 1) * Δ b` is a Frobenius algebra: the law `Δ (a * b) = Δ a * (1 ⊗ b)` follows. -/
theorem frobeniusAlgebra_of_comul_mul_left
    (h : ∀ a b : A, (comul (a * b) : A ⊗[R] A) = (a ⊗ₜ[R] (1 : A)) * comul b) :
    FrobeniusAlgebra R A := by
  have hΔ (a : A) : (comul a : A ⊗[R] A) = (a ⊗ₜ[R] (1 : A)) * comul 1 := by rw [← h, mul_one]
  have he : leftContraction ((LinearMap.mul R A).compr₂ counit) (comul (1 : A)) =
      LinearMap.id := by
    ext a
    rw [← one_mul a, ← leftContraction_tmul_one_mul, ← hΔ, leftContraction_one]
    simp
  have hc := (isFrobeniusTriple_of_snakeRelations
    (snakeRelations_of_leftContraction_eq_id he)).central
  refine FrobeniusAlgebra.of_comul_mul h fun a b => ?_
  rw [hΔ, hc, hΔ a, hc, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Over a commutative ring, an algebra with a coalgebra structure such that
`Δ (a * b) = Δ a * (1 ⊗ b)` is a Frobenius algebra: the law `Δ (a * b) = (a ⊗ 1) * Δ b` follows. -/
theorem frobeniusAlgebra_of_comul_mul_right
    (h : ∀ a b : A, (comul (a * b) : A ⊗[R] A) = comul a * ((1 : A) ⊗ₜ[R] b)) :
    FrobeniusAlgebra R A := by
  have hΔ (a : A) : (comul a : A ⊗[R] A) = comul 1 * ((1 : A) ⊗ₜ[R] a) := by rw [← h, one_mul]
  have he : rightContraction ((LinearMap.mul R A).compr₂ counit) (comul (1 : A)) =
      LinearMap.id := by
    ext a
    rw [← mul_one a, ← rightContraction_mul_one_tmul, ← hΔ, rightContraction_one]
    simp
  have hc := (isFrobeniusTriple_of_snakeRelations
    (snakeRelations_of_rightContraction_eq_id he)).central
  refine FrobeniusAlgebra.of_comul_mul (fun a b => ?_) h
  rw [hΔ, ← hc, hΔ b, ← hc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Over a commutative ring, the law `Δ ∘ μ = (μ ⊗ 1) ∘ (1 ⊗ Δ)` alone makes an algebra with a
coalgebra structure a Frobenius algebra. -/
theorem frobeniusAlgebra_of_rTensor_law
    (h : (comul : A →ₗ[R] A ⊗[R] A) ∘ₗ LinearMap.mul' R A =
      (LinearMap.mul' R A).rTensor A ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
        (comul : A →ₗ[R] A ⊗[R] A).lTensor A) : FrobeniusAlgebra R A := by
  refine frobeniusAlgebra_of_comul_mul_left fun a b => ?_
  have := LinearMap.congr_fun h (a ⊗ₜ[R] b)
  simp only [LinearMap.comp_apply, LinearMap.mul'_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe] at this
  rw [this, FrobeniusAlgebra.mul_rTensor_assoc_symm_tmul, FrobeniusAlgebra.mulLeft_rTensor_apply]

/-- Over a commutative ring, the law `Δ ∘ μ = (1 ⊗ μ) ∘ (Δ ⊗ 1)` alone makes an algebra with a
coalgebra structure a Frobenius algebra. -/
theorem frobeniusAlgebra_of_lTensor_law
    (h : (comul : A →ₗ[R] A ⊗[R] A) ∘ₗ LinearMap.mul' R A =
      (LinearMap.mul' R A).lTensor A ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (comul : A →ₗ[R] A ⊗[R] A).rTensor A) : FrobeniusAlgebra R A := by
  refine frobeniusAlgebra_of_comul_mul_right fun a b => ?_
  have := LinearMap.congr_fun h (a ⊗ₜ[R] b)
  simp only [LinearMap.comp_apply, LinearMap.mul'_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe] at this
  rw [this, FrobeniusAlgebra.mul_lTensor_assoc_tmul, FrobeniusAlgebra.mulRight_lTensor_apply]

end Algebra

end Supplements
