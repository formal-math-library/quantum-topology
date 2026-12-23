import Canon.Lemmas.Links.Proofs.QuantumLattice.LocalAlgebra
import Canon.Lemmas.Quantum.Lattice.IncludeOp

/-!
# Local algebras of a finite volume

In a finite volume of an infinite lattice system, the operators `Quantum.Lattice.volumeNet` that act
only on a set of sites form the local algebra of the sites of this set inside the volume.

## Main results

* `Published.Links.QuantumLattice.volumeNet_eq_localAlgebra`: the two algebras are equal.
-/

namespace Published.Links.QuantumLattice

/-- In a finite volume `Λ`, the operators `Quantum.Lattice.volumeNet` of a finite set `S` of sites,
which need not lie in `Λ`, form the local algebra `Published.QuantumLattice.localAlgebra` of the
sites of `Λ` that lie in `S`. -/
theorem volumeNet_eq_localAlgebra {V : Type*} [DecidableEq V] (d : V → ℕ) (Λ S : Finset V) :
    Quantum.Lattice.volumeNet d Λ S =
      Published.QuantumLattice.localAlgebra (fun x : Λ => Fin (d x)) {x : Λ | (x : V) ∈ S} := by
  rw [Quantum.Lattice.volumeNet, operatorNet_eq_localAlgebra]
  simp

end Published.Links.QuantumLattice
