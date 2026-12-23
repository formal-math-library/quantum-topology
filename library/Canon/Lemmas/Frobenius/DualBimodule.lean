/-
Frobenius algebras as algebras that are isomorphic to their dual bimodule.
-/
import Canon.Frobenius.NondegenerateTrace

/-!
# Nondegenerate traces and isomorphisms with the dual bimodule

The dual of an algebra `A` is a bimodule by `(x · f · y) (z) = f (y z x)`.  A nondegenerate trace is
the value at `1` of an isomorphism of `A` with this bimodule, and it determines the isomorphism.

## Main results

* `Frobenius.isNondegenerateTrace_iff_existsUnique_linearEquiv`.
-/

namespace Frobenius

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- **A nondegenerate trace is an isomorphism of an algebra with its dual bimodule.**  The form `tr`
is a nondegenerate trace exactly when an isomorphism of bimodules from `A` to its dual sends `1` to
`tr`; this isomorphism is unique. -/
theorem isNondegenerateTrace_iff_existsUnique_linearEquiv (tr : A →ₗ[k] k) :
    IsNondegenerateTrace tr ↔ ∃! e : A ≃ₗ[k] Module.Dual k A,
      (∀ x a y z, e (x * a * y) z = e a (y * z * x)) ∧ e 1 = tr := by
  constructor
  · intro h
    have hc : ∀ a b, tr (a * b) = tr (b * a) := fun a b =>
      sub_eq_zero.1 ((map_sub tr _ _).symm.trans (h.map_commutator a b))
    refine ⟨LinearEquiv.ofBijective ((LinearMap.mul k A).compr₂ tr) h.bijective,
      ⟨fun x a y z => ?_, LinearMap.ext fun z => congrArg tr (one_mul z)⟩, fun e he => ?_⟩
    · change tr (x * a * y * z) = tr (a * (y * z * x))
      rw [mul_assoc, mul_assoc, hc x, mul_assoc, mul_assoc]
    · ext a z
      have := he.1 a 1 1 z
      rw [mul_one, mul_one, one_mul, he.2, hc] at this
      exact this
  · rintro ⟨e, ⟨he, h1⟩, -⟩
    have key : ∀ a z, e a z = tr (a * z) := fun a z => by
      have := he 1 1 a z
      rwa [one_mul, one_mul, mul_one, h1] at this
    refine ⟨fun a b => ?_, ?_⟩
    · have := he a 1 1 b
      rw [mul_one, mul_one, one_mul, h1, key] at this
      rw [map_sub, this, sub_self]
    · convert e.bijective using 2 with a
      exact LinearMap.ext fun z => (key a z).symm

end Frobenius
