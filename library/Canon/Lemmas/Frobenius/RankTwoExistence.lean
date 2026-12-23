/-
Frobenius structures on a free algebra from a nondegenerate functional.
-/
import Canon.Lemmas.Frobenius.Basic
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The comultiplication of a nondegenerate functional

A functional `ε` on a commutative algebra that is free on a finite basis, with `a ↦ ε (a ·)`
bijective, is the counit of exactly one comultiplication satisfying the Frobenius law; conversely
the counit of a Frobenius algebra is such a functional.

## Main results

* `FrobeniusAlgebra.existsUnique_comul_of_bijective`: the comultiplication of `ε`.
* `FrobeniusAlgebra.bijective_counit_mulLeft`: the counit is nondegenerate.
-/

open scoped TensorProduct

open Coalgebra

namespace FrobeniusAlgebra

variable {R : Type*} {A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- A nondegenerate functional on a free algebra is the counit of exactly one comultiplication
that satisfies the Frobenius law. -/
theorem existsUnique_comul_of_bijective {ι : Type*} [Fintype ι] (b : Module.Basis ι R A)
    (ε : A →ₗ[R] R) (hε : Function.Bijective fun a : A => ε ∘ₗ LinearMap.mulLeft R a) :
    ∃! Δ : A →ₗ[R] A ⊗[R] A, ∃ C : Coalgebra R A,
      C.comul = Δ ∧ C.counit = ε ∧ @FrobeniusAlgebra R A _ _ _ C := by
  choose d hd using fun i => hε.2 (b.coord i)
  have hd' : ∀ i c, ε (d i * c) = b.repr c i := fun i c => LinearMap.congr_fun (hd i) c
  have h₂ : ∀ a, ∑ i, ε (d i * a) • b i = a := fun a => by
    simp only [hd']
    exact b.sum_repr a
  have h₁ : ∀ a, ∑ i, ε (a * b i) • d i = a := fun a => hε.1 <| LinearMap.ext fun c => by
    show ε ((∑ i, ε (a * b i) • d i) * c) = ε (a * c)
    conv_rhs => rw [← b.sum_repr c, Finset.mul_sum, map_sum]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hd',
      mul_comm]
  refine ⟨_, ⟨Frobenius.coalgebraOfCopairing ε Finset.univ b d h₁ h₂, rfl, rfl,
    of_copairing ε _ b d h₁ h₂⟩, ?_⟩
  rintro Δ ⟨C, rfl, hC, hF⟩
  exact comul_eq_of_counit_eq C _ hF (of_copairing ε _ b d h₁ h₂) hC

/-- The counit of a commutative Frobenius algebra is a nondegenerate functional. -/
theorem bijective_counit_mulLeft [Coalgebra R A] [FrobeniusAlgebra R A] :
    Function.Bijective fun a : A => (counit : A →ₗ[R] R) ∘ₗ LinearMap.mulLeft R a := by
  refine ⟨fun a a' h => eq_of_counit_mul_left (R := R) fun c => LinearMap.congr_fun h c,
    fun g => ?_⟩
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  refine ⟨∑ i ∈ S, g i.1 • i.2, LinearMap.ext fun c => ?_⟩
  show (counit ((∑ i ∈ S, g i.1 • i.2) * c) : R) = g c
  conv_rhs => rw [← sum_counit_mul_smul' S Prod.fst Prod.snd hS c, map_sum]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

end FrobeniusAlgebra
