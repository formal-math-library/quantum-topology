/-
The pivotal element of the restricted quantum group over a field of any characteristic.
-/
import Canon.Lemmas.Export.QuantumGroup.Pivotal
import Canon.Lemmas.Tilting.PivotalElement

/-!
# The pivotal element `K_{2ρ}` over any field

For a Cartan datum of finite type the restricted quantum group at a unit of any field is a Hopf
algebra, `QuantumGroup.RestrictedUq.hopfAlgebraOfIsFiniteType`.  The element `K_{2ρ}` is pivotal
for every Hopf algebra structure that is equal to it:
`FurtherTheory.isPivotalElem_K_twoRho_of_eq`.
-/

namespace FurtherTheory

open QuantumGroup

/-- For a Cartan datum of finite type the element `K_{2ρ}` of the restricted quantum group at a
unit of any field is pivotal: it is group-like, and the square of the antipode is the conjugation
by it. -/
theorem isPivotalElem_K_twoRho_of_eq {I : Type*} [Fintype I] {C : CartanDatum I}
    (hC : C.IsFiniteType) {k : Type*} [Field k] {ζ : kˣ}
    [H : HopfAlgebra k (RestrictedUq (RootDatum.rootLattice C) k ζ)]
    (hH : H = RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC) :
    Hopf.IsPivotalElem k (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) := by
  subst hH
  exact Export.RestrictedUq.isPivotalElem_K _ hC k ζ (RestrictedUq.pairing_twoRho C hC)

end FurtherTheory
