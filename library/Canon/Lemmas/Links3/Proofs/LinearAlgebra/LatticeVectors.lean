import Canon.Lemmas.Greene.Lattice
import Canon.Published3.LinearAlgebra.LatticeVectors

/-!
# Reducible and breakable vectors in the proof of Greene's theorem

The reducible and the breakable vectors of a lattice are the same in the comparison of changemaker
lattices with linear lattices.
-/

namespace Published3.Links.LatticeVectors

variable {L : Type*} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L) (v : L)

/-- The two notions of a reducible vector agree. -/
theorem isReducible_iff : Greene.IsReducible B v ↔ IsReducibleVector B v := by
  simp only [Greene.IsReducible, IsReducibleVector, eq_comm]

/-- The two notions of a breakable vector agree. -/
theorem isBreakable_iff : Greene.IsBreakable B v ↔ IsBreakableVector B v := by
  simp only [Greene.IsBreakable, IsBreakableVector, eq_comm, and_left_comm]

end Published3.Links.LatticeVectors
