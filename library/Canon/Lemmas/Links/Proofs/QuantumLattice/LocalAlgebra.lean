import Canon.Lemmas.LatticeDynamics.OperatorNet
import Canon.Published.QuantumLattice.LocalAlgebra

/-!
# Local algebras of a quantum lattice system in two descriptions

The local algebra of a set of sites is described in the library in two ways: as the range of
`A ↦ A ⊗ 1`, with `A` on the tensor factors of these sites (`LatticeDynamics.operatorNet`), and as
the algebra of the operators whose support lies in this set
(`Published.QuantumLattice.localAlgebra`). The two are equal.

## Main results

* `Published.Links.QuantumLattice.operatorNet_eq_localAlgebra`: the two algebras are equal.
-/

namespace Published.Links.QuantumLattice

variable {X : Type*} [Fintype X] [DecidableEq X] (L : X → Type*) [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- The algebra `LatticeDynamics.operatorNet` of the operators `A ⊗ 1` on a set of sites is the
local algebra `Published.QuantumLattice.localAlgebra` of this set. -/
theorem operatorNet_eq_localAlgebra (S : Finset X) :
    LatticeDynamics.operatorNet X L S = Published.QuantumLattice.localAlgebra L (S : Set X) :=
  SetLike.ext fun _ => LatticeDynamics.mem_operatorNet_iff_support_subset

end Published.Links.QuantumLattice
