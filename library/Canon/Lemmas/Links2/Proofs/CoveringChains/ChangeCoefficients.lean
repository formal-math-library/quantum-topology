import Canon.Lemmas.CWComplex.CoveringCoefficients
import Canon.Published2.CoveringChains

/-!
# Change of coefficients in the chains of a covering

The proofs on torsion change the coefficients of the cellular chains of a covering from the integers
to a commutative ring.  The official change of coefficients goes along any homomorphism of
commutative rings.

## Main results

* `Published2.Links.CoveringChains.equivariantChangeCoeff_eq`
-/

open Topology.RelCWComplex

universe u u' v w

namespace Published2.Links.CoveringChains

/-- **Change of coefficients in the chains of a covering.** The map `equivariantChangeCoeff` is the
official one for the homomorphism from the integers to the ring `R`, for every covering with a group
of a CW complex and in every degree. -/
theorem equivariantChangeCoeff_eq {R : Type v} [CommRing R] {E : Type u} {X : Type u'}
    [TopologicalSpace E] [TopologicalSpace X] [T2Space X] {p : E → X} {C D : Set X}
    [Topology.RelCWComplex C D] {G : Type w} [Group G] [MulAction G E] [ContinuousConstSMul G E]
    (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ)
    (x : (equivariantCellularComplex ℤ C G hp).X n) :
    equivariantChangeCoeff R C G hp n x =
      Published2.CoveringChains.changeCoefficients (Int.castRingHom R) hp n x :=
  rfl

end Published2.Links.CoveringChains
