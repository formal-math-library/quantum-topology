/-
Automorphisms of abelian Lie algebras.
-/
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Automorphisms of a commutative algebra as a Lie algebra

A commutative algebra is an abelian Lie algebra with the commutator as its bracket, so each of its
linear automorphisms is an automorphism of this Lie algebra.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published.Lie

/-- A linear automorphism of a commutative algebra, as an automorphism of the abelian Lie algebra of
its commutators. -/
def ofLinearEquiv {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (e : S ≃ₗ[R] S) :
    S ≃ₗ⁅R⁆ S where
  __ := e
  map_lie' := by
    intro x y
    simp [LieRing.of_associative_ring_bracket, mul_comm]

/-- The automorphism is the given map. -/
@[simp]
theorem ofLinearEquiv_apply {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (e : S ≃ₗ[R] S)
    (x : S) : ofLinearEquiv e x = e x := rfl

end Published.Lie
