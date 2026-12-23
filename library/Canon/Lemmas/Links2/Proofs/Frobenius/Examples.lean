/-
The two Frobenius algebras of the examples of the proofs and the official ones.
-/
import Canon.Other.Proofs.Lemmas.TQFT.Morse.Examples
import Canon.Published2.FrobeniusAlgebra

/-!
# The rationals and their square as Frobenius algebras

The examples of the proofs use two Frobenius algebras: the rationals, and pairs of rationals with
the sum of the coordinates as counit. They are the official trivial Frobenius algebra `ground ℚ` and
the direct sum of two copies of it.

## Main results

* `Published2.Links.Frobenius.structureEquiv`: the Frobenius triples of the proofs are the official
  Frobenius structures on an algebra.
* `Published2.Links.Frobenius.rationals_obj`: the rationals are the trivial Frobenius algebra.
* `Published2.Links.Frobenius.structureEquiv_rationalPairTriple`: the pairs of rationals are the
  direct sum of two copies.
-/

open scoped TensorProduct

noncomputable section

namespace Published2.Links.Frobenius

/-- The Frobenius triples of the proofs on an algebra `A` are the official Frobenius structures on
`A`, with the same counit and the same copairing. -/
@[simps]
def structureEquiv (k A : Type*) [CommRing k] [Ring A] [Algebra k A] :
    Canon.FrobeniusTriple k A ≃ Algebra.FrobeniusStructure k A where
  toFun F := ⟨F.counit, F.copairing, F.central, F.counit_left, F.counit_right⟩
  invFun F := ⟨F.counit, F.copairing, F.isBimoduleCentral, F.lid_rTensor_copairing,
    F.rid_lTensor_copairing⟩

/-- A Frobenius structure is determined by its counit and its copairing. -/
theorem structure_ext {k A : Type*} [CommRing k] [Ring A] [Algebra k A] :
    ∀ {F G : Algebra.FrobeniusStructure k A}, F.counit = G.counit → F.copairing = G.copairing → F = G
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl, rfl => rfl

/-- The commutative ring `k` with its identity as counit is the official trivial Frobenius algebra.
-/
theorem structureEquiv_scaledPair_one (k : Type*) [CommRing k] :
    structureEquiv k k (Canon.Examples.Frobenius.scaledPair 1) = FrobeniusAlgebra.ground k :=
  structure_ext (by simp [Canon.Examples.Frobenius.scaledPair, FrobeniusAlgebra.ground])
    (by simp [Canon.Examples.Frobenius.scaledPair, FrobeniusAlgebra.ground])

/-- **The rationals** as a Frobenius algebra in the sense of the proofs are the Frobenius algebra of
the official trivial structure on `ℚ`. -/
theorem rationals_obj : Canon.MorseExample.rationals.obj =
    Canon.FrobeniusAlgebra.ofTriple ((structureEquiv ℚ ℚ).symm (FrobeniusAlgebra.ground ℚ)) := by
  rw [← structureEquiv_scaledPair_one, Equiv.symm_apply_apply]
  rfl

/-- **The pairs of rationals** with the sum of the coordinates as counit are the official direct sum
of two copies of the trivial Frobenius algebra `ℚ`. -/
theorem structureEquiv_rationalPairTriple :
    structureEquiv ℚ (ℚ × ℚ) Canon.MorseExample.rationalPairTriple =
      FrobeniusAlgebra.directSum (FrobeniusAlgebra.ground ℚ) (FrobeniusAlgebra.ground ℚ) :=
  structure_ext
    (by ext <;> simp [Canon.MorseExample.rationalPairTriple, FrobeniusAlgebra.directSum,
      FrobeniusAlgebra.ground])
    (by simp [Canon.MorseExample.rationalPairTriple, FrobeniusAlgebra.directSum,
      FrobeniusAlgebra.ground])

end Published2.Links.Frobenius
