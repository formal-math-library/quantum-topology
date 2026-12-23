/-
Positive bases of algebras over the integers.
-/
import Canon.Algebra.PositiveBasis
import Canon.Other.Proofs.Algebra.PositiveBasis
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Positive bases over the integers

A positive basis of an algebra over the integers is described in two ways: as a basis in Mathlib's
sense whose structure constants are nonnegative (`Canon.IsPositiveBasis`), or as a family of
elements that is a basis and whose products expand with nonnegative coefficients
(`Algebra.IsPositiveBasis`). The two descriptions agree.

## Main results

* `isPositiveBasis`: a basis has one of the two properties if and only if it has the other.
* `isPositiveBasis_iff_exists`: each family with `Algebra.IsPositiveBasis` is a basis with
  `Canon.IsPositiveBasis`.
-/

namespace Published.Links.PositiveBasis

variable {ι A : Type*} [Semiring A] [Algebra ℤ A]

/-- **Positive bases.** A basis `b` of an algebra over the integers satisfies
`Canon.IsPositiveBasis` if and only if the family of its elements satisfies
`Algebra.IsPositiveBasis` over the integers. -/
theorem isPositiveBasis (b : Module.Basis ι ℤ A) :
    Canon.IsPositiveBasis b ↔ Algebra.IsPositiveBasis ℤ b := by
  refine ⟨fun h => ⟨b.linearIndependent, b.span_eq, fun i j =>
    ⟨b.repr (b i * b j), h i j, (b.linearCombination_repr _).symm⟩⟩, fun h i j k => ?_⟩
  obtain ⟨m, hm, e⟩ := h.2.2 i j
  have : b.repr (b i * b j) = m := (congrArg b.repr e).trans (b.repr_linearCombination m)
  exact this ▸ hm k

/-- A family of elements of an algebra over the integers satisfies `Algebra.IsPositiveBasis` if and
only if it is the family of elements of a basis that satisfies `Canon.IsPositiveBasis`. -/
theorem isPositiveBasis_iff_exists (x : ι → A) :
    Algebra.IsPositiveBasis ℤ x ↔ ∃ b : Module.Basis ι ℤ A, ⇑b = x ∧ Canon.IsPositiveBasis b := by
  constructor
  · intro h
    have e : ⇑(Module.Basis.mk h.1 h.2.1.ge) = x := Module.Basis.coe_mk ..
    exact ⟨.mk h.1 h.2.1.ge, e, (isPositiveBasis _).2 (e.symm ▸ h)⟩
  · rintro ⟨b, rfl, h⟩
    exact (isPositiveBasis b).1 h

end Published.Links.PositiveBasis
