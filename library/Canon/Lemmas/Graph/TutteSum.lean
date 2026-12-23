/-
The Tutte polynomial of a multigraph on a finite type of edges as a sum over finite sets.
-/
import Canon.Graph.Tutte

/-!
# The Tutte polynomial as a sum over finite sets of edges

When every element of a finite type `β` is an edge of the finite multigraph `G : Graph α β`, the
sum defining the Tutte polynomial of `G` runs over all `A : Finset β`.
-/

namespace Graph

variable {α β : Type*}

/-- The Tutte polynomial of a finite multigraph whose edges are all the elements of a finite
type, as a sum over the finite sets of edges. -/
theorem tuttePolynomial_eq_sum_univ [Fintype β] (G : Graph α β) (hV : G.vertexSet.Finite)
    (hE : G.edgeSet = Set.univ) :
    G.tuttePolynomialB = ∑ A : Finset β,
      (MvPolynomial.X 0 - 1) ^ (G.rank Set.univ - G.rank (A : Set β)) *
        (MvPolynomial.X 1 - 1) ^ G.nullity (A : Set β) := by
  classical
  have hfin : G.vertexSet.Finite ∧ G.edgeSet.Finite := ⟨hV, hE ▸ Set.finite_univ⟩
  unfold tuttePolynomialB
  rw [dif_pos hfin]
  have h1 : hfin.2.toFinset = Finset.univ := by
    ext e
    simp [hE]
  rw [h1, Finset.powerset_univ, hE]

end Graph
