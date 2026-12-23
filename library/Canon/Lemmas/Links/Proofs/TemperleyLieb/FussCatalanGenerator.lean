import Canon.Lemmas.TemperleyLieb.FussCatalan.TangleValues

/-!
# Generators of the Fuss–Catalan algebras as diagrams

A generator of a Fuss–Catalan algebra has `r` nested arcs on each edge at the boundary of two
neighbouring blocks of strands. `TemperleyLiebB.FussCatalan.blockGen` is the generator as an element
of the algebra, and `TemperleyLiebB.FussCatalan.blockDiagram` is the diagram. The diagrams are a
basis of the algebra, and the generator is the basis vector of this diagram and of no other one.

## Main results

* `Published.Links.FussCatalanGenerator.blockGen_eq_basis`: the generator is the basis vector of
  the diagram.
* `Published.Links.FussCatalanGenerator.basis_eq_blockGen_iff`: no other diagram has this basis
  vector.
-/

namespace Published.Links.FussCatalanGenerator

open TemperleyLiebB.FussCatalan

variable {K : Type*} [CommRing K] {k : ℕ} [NeZero k] (a : Fin k → K)
  {n j r : ℕ} (hj : 1 ≤ j) (hjn : j < n) (hr : r ≤ k)

/-- The generator `TemperleyLiebB.FussCatalan.blockGen` is the basis vector of the diagram
`TemperleyLiebB.FussCatalan.blockDiagram`, over every commutative ring and for all loop values. -/
theorem blockGen_eq_basis :
    blockGen a n j r hj hjn hr = basis K a n (blockDiagram n j r hj hjn hr) :=
  rfl

/-- The diagram `TemperleyLiebB.FussCatalan.blockDiagram` is the only one whose basis vector is the
generator `TemperleyLiebB.FussCatalan.blockGen`. So over a nontrivial ring the generator and the
diagram determine each other. -/
theorem basis_eq_blockGen_iff [Nontrivial K] (D : AdmissibleDiagram k n) :
    basis K a n D = blockGen a n j r hj hjn hr ↔ D = blockDiagram n j r hj hjn hr :=
  (basis K a n).injective.eq_iff

end Published.Links.FussCatalanGenerator
