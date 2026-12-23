/-
The antipode identities of a Hopf algebra, for an anti-endomorphism, are stable under products.
-/
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Opposite

/-!
# Checking the antipode identities on generators

Let `A` be an algebra over a commutative semiring `R`, with algebra maps `Δ : A → A ⊗ A` and
`ε : A → R`, and let `S : A → Aᵐᵒᵖ` be an algebra map, that is, an anti-endomorphism of `A`.
The set of `a` with `∑ S(a₁) a₂ = ε(a) 1` is closed under products, and so is the set of `a` with
`∑ a₁ S(a₂) = ε(a) 1`. Both contain `1` and are closed under sums and scalars, so each antipode
identity holds on all of `A` as soon as it holds on a set of algebra generators.

## Main results

* `Hopf.antiHomLinear S`: the `R`-linear endomorphism of `A` underlying `S`.
* `Hopf.antipode_left_mul`, `Hopf.antipode_right_mul`: the two closure properties.
* `Hopf.antipode_left_algebraMap`, `Hopf.antipode_right_algebraMap`: both identities hold on
  the scalars.
-/

open TensorProduct

namespace Hopf

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The linear endomorphism of `A` underlying an algebra map `S : A → Aᵐᵒᵖ`. -/
def antiHomLinear (S : A →ₐ[R] Aᵐᵒᵖ) : A →ₗ[R] A :=
  (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ S.toLinearMap

/-- The underlying linear map of an anti-endomorphism sends `a` to `S a`, read in `A`. -/
@[simp] theorem antiHomLinear_apply (S : A →ₐ[R] Aᵐᵒᵖ) (a : A) :
    antiHomLinear S a = (S a).unop := rfl

variable (S : A →ₐ[R] Aᵐᵒᵖ)

/-- The linear map `x ⊗ y ↦ (c ↦ S x * c * y)` from `A ⊗ A` to the endomorphisms of `A`. -/
noncomputable def sandwichLeft : A ⊗[R] A →ₗ[R] A →ₗ[R] A :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun x y => LinearMap.mulLeft R (antiHomLinear S x) ∘ₗ LinearMap.mulRight R y)
    (fun x x' y => by ext c; simp [add_mul])
    (fun r x y => by ext c; simp)
    (fun x y y' => by ext c; simp [mul_add])
    (fun r x y => by ext c; simp))

/-- On a pure tensor, `sandwichLeft S (x ⊗ y) c = S x * (c * y)`. -/
@[simp] theorem sandwichLeft_tmul (x y c : A) :
    sandwichLeft S (x ⊗ₜ y) c = (S x).unop * (c * y) := by
  simp [sandwichLeft]

/-- The linear map `x ⊗ y ↦ (c ↦ x * c * S y)` from `A ⊗ A` to the endomorphisms of `A`. -/
noncomputable def sandwichRight : A ⊗[R] A →ₗ[R] A →ₗ[R] A :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun x y => LinearMap.mulLeft R x ∘ₗ LinearMap.mulRight R (antiHomLinear S y))
    (fun x x' y => by ext c; simp [add_mul])
    (fun r x y => by ext c; simp)
    (fun x y y' => by ext c; simp [mul_add])
    (fun r x y => by ext c; simp))

/-- On a pure tensor, `sandwichRight S (x ⊗ y) c = x * (c * S y)`. -/
@[simp] theorem sandwichRight_tmul (x y c : A) :
    sandwichRight S (x ⊗ₜ y) c = x * (c * (S y).unop) := by
  simp [sandwichRight]

/-- With `φ (x ⊗ y) = S x * y`, one has `φ (s * t) = ∑ S(t₁) * φ s * t₂`. -/
theorem mul'_rTensor_mul (s t : A ⊗[R] A) :
    LinearMap.mul' R A ((antiHomLinear S).rTensor A (s * t)) =
      sandwichLeft S t (LinearMap.mul' R A ((antiHomLinear S).rTensor A s)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s₁ s₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, LinearMap.add_apply]
    | tmul x' y' => simp [mul_assoc]

/-- `∑ S(t₁) * 1 * t₂ = ∑ S(t₁) t₂`. -/
theorem sandwichLeft_one (t : A ⊗[R] A) :
    sandwichLeft S t 1 = LinearMap.mul' R A ((antiHomLinear S).rTensor A t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, LinearMap.add_apply]
  | tmul x' y' => simp

/-- With `φ (x ⊗ y) = x * S y`, one has `φ (s * t) = ∑ s₁ * φ t * S(s₂)`. -/
theorem mul'_lTensor_mul (s t : A ⊗[R] A) :
    LinearMap.mul' R A ((antiHomLinear S).lTensor A (s * t)) =
      sandwichRight S s (LinearMap.mul' R A ((antiHomLinear S).lTensor A t)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s₁ s₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂, LinearMap.add_apply]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | tmul x' y' => simp [mul_assoc]

/-- `∑ t₁ * 1 * S(t₂) = ∑ t₁ S(t₂)`. -/
theorem sandwichRight_one (t : A ⊗[R] A) :
    sandwichRight S t 1 = LinearMap.mul' R A ((antiHomLinear S).lTensor A t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, LinearMap.add_apply]
  | tmul x' y' => simp

variable (Δ : A →ₐ[R] A ⊗[R] A) (ε : A →ₐ[R] R)

/-- The left antipode identity `∑ S(a₁) a₂ = ε(a)` is stable under products, for an
anti-endomorphism `S` and multiplicative `Δ`, `ε`. -/
theorem antipode_left_mul {a b : A}
    (ha : LinearMap.mul' R A ((antiHomLinear S).rTensor A (Δ a)) = algebraMap R A (ε a))
    (hb : LinearMap.mul' R A ((antiHomLinear S).rTensor A (Δ b)) = algebraMap R A (ε b)) :
    LinearMap.mul' R A ((antiHomLinear S).rTensor A (Δ (a * b))) = algebraMap R A (ε (a * b)) := by
  rw [map_mul, mul'_rTensor_mul, ha, Algebra.algebraMap_eq_smul_one, map_smul,
    sandwichLeft_one, hb, map_mul, map_mul, Algebra.smul_def]

/-- The right antipode identity `∑ a₁ S(a₂) = ε(a)` is stable under products, for an
anti-endomorphism `S` and multiplicative `Δ`, `ε`. -/
theorem antipode_right_mul {a b : A}
    (ha : LinearMap.mul' R A ((antiHomLinear S).lTensor A (Δ a)) = algebraMap R A (ε a))
    (hb : LinearMap.mul' R A ((antiHomLinear S).lTensor A (Δ b)) = algebraMap R A (ε b)) :
    LinearMap.mul' R A ((antiHomLinear S).lTensor A (Δ (a * b))) = algebraMap R A (ε (a * b)) := by
  rw [map_mul, mul'_lTensor_mul, hb, Algebra.algebraMap_eq_smul_one, map_smul,
    sandwichRight_one, ha, map_mul, map_mul, Algebra.smul_def]
  exact Algebra.commutes _ _

/-- The left antipode identity holds on the scalars. -/
theorem antipode_left_algebraMap (r : R) :
    LinearMap.mul' R A ((antiHomLinear S).rTensor A (Δ (algebraMap R A r))) =
      algebraMap R A (ε (algebraMap R A r)) := by
  simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]

/-- The right antipode identity holds on the scalars. -/
theorem antipode_right_algebraMap (r : R) :
    LinearMap.mul' R A ((antiHomLinear S).lTensor A (Δ (algebraMap R A r))) =
      algebraMap R A (ε (algebraMap R A r)) := by
  simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]

end Hopf
