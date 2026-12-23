/-
Extension of scalars of commutative separable Frobenius algebras.
-/
import Canon.Lemmas.FurtherTheory.Morita.BaseChangeAxioms
import Canon.Lemmas.Morita.FrobeniusDual

/-!
# Extension of scalars of Frobenius algebras

Let `K` be a commutative algebra over a commutative ring `k` and `A` a commutative `k`-algebra with
a form `t` and an inverse element `e` as in `Morita.Alg2.FrobeniusForm`.  Then `K ⊗ A` has the form
`r ⊗ a ↦ r t(a)` and the image of `e` as inverse element.

## Main definitions

* `FurtherTheory.MoritaBaseChange.frobeniusForm K F`: this form on `K ⊗ A`.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct

namespace FurtherTheory.MoritaBaseChange

open Morita Morita.Alg2

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  {A : Type u} [CommRing A] [Algebra k A]

/-- The inverse of the comparison of tensor products at `1 ⊗ (a ⊗ b)`. -/
theorem distribAlg_symm_tmul (a b : A) :
    (distribAlg K A A).symm ((1 : K) ⊗ₜ[k] (a ⊗ₜ[k] b)) =
      ((1 : K) ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b) := by
  rw [AlgEquiv.symm_apply_eq]
  exact congrArg (fun r : K => r ⊗ₜ[k] (a ⊗ₜ[k] b)) (mul_one (1 : K)).symm

/-- The form `r ⊗ a ↦ r t(a)` on `K ⊗ A`. -/
def form (t : A →ₗ[k] k) : K ⊗[k] A →ₗ[K] K :=
  (Algebra.TensorProduct.rid k K K).toLinearMap ∘ₗ t.baseChange K

/-- The extended form at a pure tensor. -/
theorem form_tmul (t : A →ₗ[k] k) (r : K) (a : A) : form K t (r ⊗ₜ[k] a) = t a • r :=
  rfl

/-- The element of `(K ⊗ A) ⊗_K (K ⊗ A)` of an element of `A ⊗ A`. -/
def elem (z : A ⊗[k] A) : (K ⊗[k] A) ⊗[K] (K ⊗[k] A) :=
  (distribAlg K A A).symm ((1 : K) ⊗ₜ[k] z)

/-- The extension of a pure tensor. -/
theorem elem_tmul (a b : A) : elem K (a ⊗ₜ[k] b) = ((1 : K) ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b) :=
  distribAlg_symm_tmul K a b

/-- The extension of zero. -/
theorem elem_zero : elem K (0 : A ⊗[k] A) = 0 := by
  rw [elem, TensorProduct.tmul_zero, map_zero]

/-- The extension of a sum. -/
theorem elem_add (z w : A ⊗[k] A) : elem K (z + w) = elem K z + elem K w := by
  rw [elem, TensorProduct.tmul_add, map_add, elem, elem]

/-- The extension of a product. -/
theorem elem_mul (z w : A ⊗[k] A) : elem K (z * w) = elem K z * elem K w := by
  rw [elem, elem, elem, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- Contracting the second factor commutes with extension of scalars. -/
theorem contract_right (t : A →ₗ[k] k) (z : A ⊗[k] A) :
    TensorProduct.rid K (K ⊗[k] A) (TensorProduct.map LinearMap.id (form K t) (elem K z)) =
      (1 : K) ⊗ₜ[k] TensorProduct.rid k A (TensorProduct.map LinearMap.id t z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [elem_zero, map_zero, map_zero, map_zero, map_zero, TensorProduct.tmul_zero]
  | add z w hz hw => rw [elem_add, map_add, map_add, map_add, map_add, hz, hw,
      TensorProduct.tmul_add]
  | tmul a b =>
    rw [elem_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.rid_tmul,
      TensorProduct.rid_tmul, form_tmul]
    simp [TensorProduct.smul_tmul']

/-- Contracting the first factor commutes with extension of scalars. -/
theorem contract_left (t : A →ₗ[k] k) (z : A ⊗[k] A) :
    TensorProduct.lid K (K ⊗[k] A) (TensorProduct.map (form K t) LinearMap.id (elem K z)) =
      (1 : K) ⊗ₜ[k] TensorProduct.lid k A (TensorProduct.map t LinearMap.id z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [elem_zero, map_zero, map_zero, map_zero, map_zero, TensorProduct.tmul_zero]
  | add z w hz hw => rw [elem_add, map_add, map_add, map_add, map_add, hz, hw,
      TensorProduct.tmul_add]
  | tmul a b =>
    rw [elem_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, form_tmul]
    simp [TensorProduct.smul_tmul']

/-- Multiplying the two factors commutes with extension of scalars. -/
theorem mul_elem (z : A ⊗[k] A) : Algebra.TensorProduct.lmul' K (S := K ⊗[k] A) (elem K z) =
    (1 : K) ⊗ₜ[k] Algebra.TensorProduct.lmul' k (S := A) z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [elem_zero, map_zero, map_zero, TensorProduct.tmul_zero]
  | add z w hz hw => rw [elem_add, map_add, map_add, hz, hw, TensorProduct.tmul_add]
  | tmul a b =>
    rw [elem_tmul, Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The extension of a Frobenius form to `K ⊗ A`. -/
def frobeniusForm (F : FrobeniusForm k A) : FrobeniusForm K (K ⊗[k] A) where
  form := form K F.form
  elem := elem K F.elem
  central a := by
    refine LinearMap.congr_fun (f := LinearMap.mulRight K (elem K F.elem) ∘ₗ
        (Algebra.TensorProduct.includeLeft : K ⊗[k] A →ₐ[K] (K ⊗[k] A) ⊗[K] (K ⊗[k] A)).toLinearMap)
      (g := LinearMap.mulRight K (elem K F.elem) ∘ₗ
        (Algebra.TensorProduct.includeRight :
          K ⊗[k] A →ₐ[K] (K ⊗[k] A) ⊗[K] (K ⊗[k] A)).toLinearMap)
      (ext_one_tmul K fun a => ?_) a
    show ((1 : K) ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] (1 : A)) * elem K F.elem =
      ((1 : K) ⊗ₜ[k] (1 : A)) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] a) * elem K F.elem
    rw [← elem_tmul, ← elem_tmul, ← elem_mul, ← elem_mul, F.central]
  contract_right := by
    rw [contract_right, F.contract_right]
    rfl
  contract_left := by
    rw [contract_left, F.contract_left]
    rfl
  mul_elem := by
    rw [mul_elem, F.mul_elem]
    rfl

end FurtherTheory.MoritaBaseChange
