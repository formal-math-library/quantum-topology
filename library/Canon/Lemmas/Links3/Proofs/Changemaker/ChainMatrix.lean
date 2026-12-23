import Canon.Lemmas.Greene.StringLattice
import Canon.Published3.Lisca.LinearLattice
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# The Gram matrix of a chain of vertices

The proofs write down the Gram matrix of a chain of vertices with given norms. It is the official
matrix of the linear lattice with these norms as its weights.
-/

namespace Published3.Links.ChainMatrix

/-- **The Gram matrix** of a chain of vertices is that of the linear lattice. -/
theorem chainMatrix_eq_linearLattice (l : List ℤ) :
    Greene.chainMatrix l = Lisca.linearLattice l.get := by
  ext i j
  rw [Greene.chainMatrix, Lisca.linearLattice, Matrix.neg_apply,
    Plumbing.Graph.linkingMatrix, Matrix.of_apply, Matrix.of_apply]
  simp only [SimpleGraph.pathGraph_adj, Pi.neg_apply]
  split_ifs <;> simp

end Published3.Links.ChainMatrix
