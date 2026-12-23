import Canon.Lemmas.Cluster.Scattering.NatLineSum
import Canon.Published3.Cluster.DualLattice

/-!
# The lattice of exponents of fixed data

The sublattice of exponents in which some proofs find natural coefficients of theta functions is the
dual lattice `M°` of the fixed data.
-/

namespace Published3.Links.DualLattice

/-- The two lattices of exponents consist of the same families. -/
theorem multiplierLattice_eq {ι : Type*} [Fintype ι] (d : ι → ℕ+) :
    Cluster.multiplierLattice d = Published3.Cluster.dualLattice d := rfl

end Published3.Links.DualLattice
