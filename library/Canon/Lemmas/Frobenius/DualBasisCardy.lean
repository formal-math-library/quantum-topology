/-
The twisted handle map in dual bases and adjoints of linear maps between Frobenius algebras.
-/
import Canon.Lemmas.Frobenius.OfTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The Cardy sum in dual bases

For a Frobenius algebra `A` with counit `ε` the pairing `ε (a * b)` is nondegenerate, and the
composite of the coproduct, the flip and the product is `a ↦ ∑ e j * a * e' j` for bases `e`, `e'`
dual for it. Isomorphisms that preserve counits commute with adjoints for these pairings.

## Main statements

* `FrobeniusAlgebra.finite_of_counit`: a Frobenius algebra is a finite module.
* `FrobeniusAlgebra.counit_mul_left_injective`: the counit pairing is nondegenerate.
* `FrobeniusAlgebra.mul'_comm_comul_eq_sum`: the Cardy sum.
* `FrobeniusAlgebra.adjoint_comm`: isomorphisms preserving counits commute with adjoints.
-/

open Coalgebra Module
open scoped TensorProduct

namespace FrobeniusAlgebra

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Coalgebra R A] [FrobeniusAlgebra R A]

include R in
/-- A Frobenius algebra is a finite module. -/
theorem finite_of_counit : Module.Finite R A :=
  (snakeRelations_comul_one (R := R) (A := A)).finite

/-- An element which pairs to zero with everything is zero. -/
theorem counit_mul_left_injective {a : A} (h : ∀ b, (counit (a * b) : R) = 0) : a = 0 :=
  bijective_mul_compr₂_counit.1 (((LinearMap.ext h).trans (map_zero _).symm) :
    (LinearMap.mul R A).compr₂ (counit : A →ₗ[R] R) a = (LinearMap.mul R A).compr₂ counit 0)

/-- If `e'` is dual to the basis `e` for the counit pairing, the coproduct, the flip and the
product compose to `a ↦ ∑ e j * a * e' j`. -/
theorem mul'_comm_comul_eq_sum (hsymm : ∀ a b : A, (counit (a * b) : R) = counit (b * a))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Basis ι R A) (e' : ι → A)
    (h : ∀ i j, (counit (e' i * e j) : R) = if i = j then 1 else 0) (a : A) :
    LinearMap.mul' R A (TensorProduct.comm R A A (comul a)) = ∑ j, e j * a * e' j := by
  have h₁ : ∀ x : A, ∑ i, (counit (x * e' i) : R) • e i = x := fun x => by
    conv_rhs => rw [← e.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • e i) ?_
    conv_lhs => rw [← e.sum_repr x, Finset.sum_mul, map_sum]
    simp [hsymm (e _) (e' i), h]
  rw [comul_apply_of_copairing Finset.univ e' e h₁, map_sum, map_sum]
  simp [mul_assoc]

end Ring

section Field

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A]

omit [FrobeniusAlgebra k A] in
/-- Isomorphisms that preserve counits and intertwine two linear maps intertwine their
adjoints. -/
theorem adjoint_comm {B A' B' : Type*} [Ring B] [Algebra k B] [Coalgebra k B] [Ring A']
    [Algebra k A'] [Coalgebra k A'] [FrobeniusAlgebra k A'] [Ring B'] [Algebra k B']
    [Coalgebra k B'] (eA : A ≃ₐ[k] A') (eB : B ≃ₐ[k] B')
    (hA : ∀ a, (counit (eA a) : k) = counit a) (hB : ∀ b, (counit (eB b) : k) = counit b)
    {f : A →ₗ[k] B} {f' : A' →ₗ[k] B'} (hf : ∀ a, eB (f a) = f' (eA a))
    {g : B →ₗ[k] A} (hg : ∀ b a, (counit (g b * a) : k) = counit (b * f a))
    {g' : B' →ₗ[k] A'} (hg' : ∀ b a, (counit (g' b * a) : k) = counit (b * f' a)) (b : B) :
    eA (g b) = g' (eB b) := by
  refine sub_eq_zero.1 (counit_mul_left_injective (R := k) fun a' => ?_)
  obtain ⟨a, rfl⟩ := eA.surjective a'
  rw [sub_mul, map_sub, sub_eq_zero, ← map_mul, hA, hg, hg', ← hf, ← map_mul, hB]

end Field

end FrobeniusAlgebra
