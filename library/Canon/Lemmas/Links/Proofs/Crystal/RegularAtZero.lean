import Canon.Crystal.Lattice
import Canon.Other.Proofs.QuantumGroup.Crystal.Lattice

/-!
# Rational functions that are regular at zero

The ring of the rational functions over `ℚ` without a pole at `q = 0`, over which crystal lattices
are defined, stands in the library as `Crystal.regularAtZero` and as `Canon.regularAtZero`. The two
are one subalgebra of `ℚ(q)`.
-/

namespace Published.Links.Crystal

/-- The ring `Canon.regularAtZero` of the rational functions in `q` that are regular at `q = 0` is
the ring `Crystal.regularAtZero`: the two subalgebras of `ℚ(q)` are equal. -/
theorem regularAtZero_eq : Canon.regularAtZero = _root_.Crystal.regularAtZero := rfl

end Published.Links.Crystal
