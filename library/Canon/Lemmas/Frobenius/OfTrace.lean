/-
Frobenius algebras from a linear form whose pairing identifies the algebra with its dual.
-/
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.Copairing

/-!
# Frobenius algebras and non-degenerate traces

An algebra `A` over a commutative ring `R` which is a finitely generated projective module and
carries a linear form `ε` such that `a ↦ ε (a * ·)` is a bijection of `A` onto its dual is a
Frobenius algebra in the sense of the class `FrobeniusAlgebra`: there is a coalgebra structure
with counit `ε` which satisfies the Frobenius laws.  Conversely the counit of a Frobenius
algebra has this property.

## Main results

* `FrobeniusAlgebra.exists_copairing_of_snakeRelations`: a tensor satisfying the snake relations
  with the form `(a, b) ↦ ε (a * b)` is a finite sum of pure tensors `x ⊗ y`, which make up a
  copairing for `ε`.
* `FrobeniusAlgebra.exists_coalgebra_of_bijective`: the Frobenius coalgebra structure with a
  given counit whose pairing is bijective.
* `FrobeniusAlgebra.snakeRelations_comul_one`, `FrobeniusAlgebra.bijective_mul_compr₂_counit`:
  the converse.
-/

open scoped TensorProduct

namespace FrobeniusAlgebra

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A tensor which satisfies the snake relations with the form `(a, b) ↦ ε (a * b)` is a finite
sum of pure tensors `x ⊗ y`, and these pairs form a copairing for `ε`:
`∑ ε (a * x) • y = a = ∑ ε (y * a) • x` for every `a`. -/
theorem exists_copairing_of_snakeRelations {ε : A →ₗ[R] R} {e : A ⊗[R] A}
    (he : Frobenius.SnakeRelations ((LinearMap.mul R A).compr₂ ε) e) :
    ∃ s : Finset (A × A), (∀ a, ∑ p ∈ s, ε (a * p.1) • p.2 = a) ∧
      ∀ a, ∑ p ∈ s, ε (p.2 * a) • p.1 = a := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset e
  refine ⟨s, fun a => ?_, fun a => ?_⟩
  · have h := he.2 a
    rw [hs, map_sum, map_sum] at h
    simpa using h
  · have h := he.1 a
    rw [hs, map_sum, map_sum] at h
    simpa using h

/-- A finitely generated projective algebra with a linear form `ε` such that `a ↦ ε (a * ·)` is
a bijection onto the dual carries a coalgebra structure with counit `ε` which satisfies the
Frobenius laws. -/
theorem exists_coalgebra_of_bijective [Module.Finite R A] [Module.Projective R A]
    (ε : A →ₗ[R] R) (hε : Function.Bijective ((LinearMap.mul R A).compr₂ ε)) :
    ∃ c : Coalgebra R A, @Coalgebra.counit R A _ _ _ c.toCoalgebraStruct = ε ∧
      @FrobeniusAlgebra R A _ _ _ c := by
  obtain ⟨e, he⟩ := Frobenius.exists_snakeRelations hε
  obtain ⟨s, h₁, h₂⟩ := exists_copairing_of_snakeRelations he
  exact ⟨Frobenius.coalgebraOfCopairing ε s Prod.fst Prod.snd h₁ h₂, rfl,
    of_copairing ε s Prod.fst Prod.snd h₁ h₂⟩

variable [Coalgebra R A] [FrobeniusAlgebra R A]

/-- In a Frobenius algebra the coproduct of `1` satisfies the snake relations with the form
`(a, b) ↦ ε (a * b)` of the counit `ε`. -/
theorem snakeRelations_comul_one :
    Frobenius.SnakeRelations ((LinearMap.mul R A).compr₂ (Coalgebra.counit : A →ₗ[R] R))
      (Coalgebra.comul (1 : A)) := by
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [← hS, map_sum, map_sum]
    simpa using sum_counit_mul_smul' S Prod.fst Prod.snd hS a
  · rw [← hS, map_sum, map_sum]
    simpa using sum_counit_mul_smul S Prod.fst Prod.snd hS a

/-- The counit `ε` of a Frobenius algebra `A` identifies `A` with its dual: `a ↦ ε (a * ·)` is a
bijection. -/
theorem bijective_mul_compr₂_counit :
    Function.Bijective ((LinearMap.mul R A).compr₂ (Coalgebra.counit : A →ₗ[R] R)) :=
  (snakeRelations_comul_one (R := R) (A := A)).bijective

end Ring

end FrobeniusAlgebra
