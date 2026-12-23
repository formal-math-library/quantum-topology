/-
The Heisenberg evolution of the observables.
-/
import Canon.Lemmas.LatticeDynamics.Heisenberg
import Canon.Published.QuantumLattice.HeisenbergEvolution

/-!
# The Heisenberg evolution

The evolution `a ↦ exp (i t H) a exp (-i t H)` of the observables is `LatticeDynamics.heisenberg` as
a map of a C⋆-algebra, and `Published.QuantumLattice.heisenbergEvolution` as an automorphism of a
Banach algebra.

## Main results

* `heisenbergEvolution`: the two evolutions of a C⋆-algebra have the same values.
-/

namespace Published.Links.HeisenbergEvolution

/-- **Heisenberg evolution.** On a C⋆-algebra the map `LatticeDynamics.heisenberg H t` is the
automorphism `Published.QuantumLattice.heisenbergEvolution H t`, for every element `H` and every
time `t`. -/
theorem heisenbergEvolution {A : Type*} [CStarAlgebra A] (H : A) (t : ℝ) :
    LatticeDynamics.heisenberg H t = QuantumLattice.heisenbergEvolution H t :=
  rfl

end Published.Links.HeisenbergEvolution
