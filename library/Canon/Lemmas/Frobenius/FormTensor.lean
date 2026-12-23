/-
Frobenius forms on tensor products and on products of commutative algebras over a field.
-/
import Canon.RingTheory.Frobenius.Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Frobenius forms on tensor products and products

For commutative algebras `A` and `B` over a field `K` with Frobenius forms `f` and `g` (functionals
whose kernels contain no nonzero ideal, on finite-dimensional algebras):

* `LinearMap.IsFrobeniusForm.tensor`: the functional `a ⊗ b ↦ f a * g b` on `A ⊗ B` is a Frobenius
  form;
* `LinearMap.IsFrobeniusForm.coprod`: the functional `(a, b) ↦ f a + g b` on `A × B` is a
  Frobenius form;
* `LinearMap.IsFrobeniusForm.id`: the identity of `K` is a Frobenius form on `K`;
* `LinearMap.IsFrobeniusForm.of_subsingleton`: every functional on the zero algebra is one.
-/

open scoped TensorProduct

namespace LinearMap.IsFrobeniusForm

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A] {B : Type*} [CommRing B]
  [Algebra K B]

/-- An element whose products all lie in the kernel of a Frobenius form is zero. -/
theorem eq_zero_of_forall_form_mul_eq_zero {f : A →ₗ[K] K} (hf : f.IsFrobeniusForm) {a : A}
    (h : ∀ b : A, f (a * b) = 0) : a = 0 := by
  have hI := hf.eq_bot_of_le_ker (Ideal.span {a}) fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [mul_comm]
    exact h c
  exact Ideal.span_singleton_eq_bot.1 hI

/-- On a finite-dimensional algebra, a functional `f` such that only `a = 0` has `f (a b) = 0` for
every `b` is a Frobenius form. -/
theorem of_forall_form_mul_eq_zero [Module.Finite K A] {f : A →ₗ[K] K}
    (h : ∀ a : A, (∀ b : A, f (a * b) = 0) → a = 0) : f.IsFrobeniusForm :=
  ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun a ha => h a fun b =>
    hI _ (I.mul_mem_right b ha)⟩

/-- The functional `a ⊗ b ↦ f a * g b` on the tensor product of two algebras with Frobenius forms
`f` and `g` is a Frobenius form. -/
theorem tensor {f : A →ₗ[K] K} {g : B →ₗ[K] K} (hf : f.IsFrobeniusForm)
    (hg : g.IsFrobeniusForm) :
    (LinearMap.mul' K K ∘ₗ TensorProduct.map f g).IsFrobeniusForm := by
  have := hf.finite
  have := hg.finite
  refine of_forall_form_mul_eq_zero fun x hx => ?_
  classical
  let 𝒞 := Module.Free.chooseBasis K B
  have key : ∀ a' : A, (TensorProduct.lid K B).toLinearMap
      (TensorProduct.map (f ∘ₗ LinearMap.mulRight K a') LinearMap.id x) = 0 := by
    intro a'
    refine hg.eq_zero_of_forall_form_mul_eq_zero fun b' => ?_
    have h : ∀ y : A ⊗[K] B, g ((TensorProduct.lid K B).toLinearMap
        (TensorProduct.map (f ∘ₗ LinearMap.mulRight K a') LinearMap.id y) * b') =
        (LinearMap.mul' K K ∘ₗ TensorProduct.map f g) (y * (a' ⊗ₜ b')) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add y z hy hz => simp only [map_add, add_mul, hy, hz]
    rw [h]
    exact hx _
  apply (TensorProduct.equivFinsuppOfBasisRight 𝒞).injective
  rw [map_zero]
  ext i
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, Finsupp.zero_apply]
  refine hf.eq_zero_of_forall_form_mul_eq_zero fun a' => ?_
  have h : ∀ y : A ⊗[K] B, f (TensorProduct.rid K A ((𝒞.coord i).lTensor A y) * a') =
      𝒞.coord i ((TensorProduct.lid K B).toLinearMap
        (TensorProduct.map (f ∘ₗ LinearMap.mulRight K a') LinearMap.id y)) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add y z hy hz => simp only [map_add, add_mul, hy, hz]
  rw [h, key a', map_zero]

/-- The functional `(a, b) ↦ f a + g b` on the product of two algebras with Frobenius forms `f`
and `g` is a Frobenius form. -/
theorem coprod {f : A →ₗ[K] K} {g : B →ₗ[K] K} (hf : f.IsFrobeniusForm)
    (hg : g.IsFrobeniusForm) : (f.coprod g).IsFrobeniusForm := by
  have := hf.finite
  have := hg.finite
  refine of_forall_form_mul_eq_zero fun x hx => ?_
  have h1 : x.1 = 0 := hf.eq_zero_of_forall_form_mul_eq_zero fun a => by
    simpa using hx (a, 0)
  have h2 : x.2 = 0 := hg.eq_zero_of_forall_form_mul_eq_zero fun b => by
    simpa using hx (0, b)
  exact Prod.ext h1 h2

/-- The identity of the field `K` is a Frobenius form on `K`. -/
protected theorem id : (LinearMap.id : K →ₗ[K] K).IsFrobeniusForm :=
  of_forall_form_mul_eq_zero fun a ha => by simpa using ha 1

/-- Every functional on the zero algebra is a Frobenius form. -/
theorem of_subsingleton [Subsingleton A] (f : A →ₗ[K] K) : f.IsFrobeniusForm :=
  ⟨inferInstance, fun _ _ => Subsingleton.elim _ _⟩

end LinearMap.IsFrobeniusForm
