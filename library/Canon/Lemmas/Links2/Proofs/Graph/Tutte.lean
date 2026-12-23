import Canon.Graph.Tutte
import Canon.Lemmas.Graph.Classed.EndsTutteSum
import Canon.Lemmas.Graph.TutteActivities
import Canon.Other.Proofs.KnotPolynomial.Tutte

/-!
# Other forms of the Tutte polynomial

The official Tutte polynomial `Graph.tuttePolynomialB` of a finite multigraph agrees with the three
forms that proofs use: the one over the components of Mathlib's simple graph, the sum over the
bases of a rank function with their activities, and the sum for a multigraph given by the two maps
that send an edge to its ends.

## Main results

* `Published2.Links.Tutte.tuttePolynomial_eq`: the form over the components of the simple graph.
* `Published2.Links.Tutte.activitySum_rank`: the sum over the bases, for the rank of a multigraph.
* `Published2.Links.Tutte.endsTutteSum_one`: the sum for two maps of ends, with all weights `1`.
-/

open MvPolynomial
open scoped Graph

namespace Published2.Links.Tutte

section Components

variable {α β : Type*} (G : Graph α β)

/-- The components of the simple graph of a multigraph are those of the multigraph. -/
theorem numComponents_eq : Canon.Multigraph.numComponents G = G.numComponentsB :=
  G.natCard_quotient_isLink.symm

/-- The rank of a set of edges, by the components of the simple graph, is the official one. -/
theorem rank_eq (A : Set β) : Canon.Multigraph.rank G A = G.rank A := by
  rw [Canon.Multigraph.rank, numComponents_eq]
  rfl

/-- The nullity of a set of edges, by the components of the simple graph, is the official one. -/
theorem nullity_eq (A : Set β) : Canon.Multigraph.nullity G A = G.nullity A := by
  rw [Canon.Multigraph.nullity, rank_eq, Graph.nullity]

/-- **The two Tutte polynomials agree** for every multigraph with finitely many vertices and edges:
one counts the components of the spanning subgraphs in the simple graph, the other the classes of
vertices under the links. -/
theorem tuttePolynomial_eq [Finite V(G)] [Finite E(G)] :
    Canon.Multigraph.tuttePolynomial G = G.tuttePolynomialB := by
  rw [Graph.tuttePolynomialB, dif_pos ⟨Set.toFinite _, Set.toFinite _⟩,
    Canon.Multigraph.tuttePolynomial]
  simp only [rank_eq, nullity_eq]

end Components

variable {α β R : Type*} [CommRing R] {G : Graph α β}

/-- The value of the Tutte polynomial of a finite multigraph at a point of a commutative ring. -/
theorem aeval_tuttePolynomialB (hV : V(G).Finite) (hE : E(G).Finite) (a b : R) :
    aeval ![a, b] G.tuttePolynomialB = ∑ A ∈ hE.toFinset.powerset,
      (a - 1) ^ (G.rank E(G) - G.rank (A : Set β)) * (b - 1) ^ G.nullity (A : Set β) := by
  rw [Graph.tuttePolynomial_eq_sum hV hE]
  simp

/-- **The sum over the bases is the Tutte polynomial.**  For the rank of a finite multigraph with
totally ordered edges, the sum of `x ^ i * y ^ j` over the bases, `i` and `j` being the internal and
the external activity, is the value of the official Tutte polynomial at `(x, y)`. -/
theorem activitySum_rank [LinearOrder β] (hV : V(G).Finite) (hE : E(G).Finite) (x y : R) :
    Graph.activitySum (fun A => G.rank (A : Set β)) hE.toFinset x y =
      aeval ![x, y] G.tuttePolynomialB := by
  rw [← Graph.rankSum_eq_activitySum x y _ _ (Graph.isRankFunction_rank hV),
    aeval_tuttePolynomialB hV hE, Graph.rankSum, hE.coe_toFinset]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Graph.nullity, Set.inter_eq_self_of_subset_right
    (hE.coe_toFinset ▸ Finset.coe_subset.2 (Finset.mem_powerset.1 hA)), Set.ncard_coe_finset]

/-- The multigraph with the vertices `V`, the edges `E` and the ends `s e` and `t e` of the edge
`e`. -/
def endsGraph {V E : Type*} (s t : E → V) : Graph V E where
  vertexSet := Set.univ
  IsLink e x y := x = s e ∧ y = t e ∨ x = t e ∧ y = s e
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun _ _ h => h.symm.imp And.symm And.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e := by simpa using ⟨s e, t e, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink := by simp

variable {V E : Type*} (s t : E → V)

/-- The rank of a set of edges of the multigraph with given ends, by the classes of its vertices. -/
theorem rank_endsGraph [Fintype V] (A : Finset E) :
    (endsGraph s t).rank (A : Set E) = Fintype.card V - Graph.endsClasses s t A := by
  have h : V(endsGraph s t).ncard = Fintype.card V := by
    rw [show V(endsGraph s t) = Set.univ from rfl, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [Graph.rank, h, Graph.endsClasses]
  refine congrArg _ (Relation.natCard_quotient_eqvGen_congr (Equiv.Set.univ V) ?_ ?_)
  · rintro x y ⟨e, he, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · exact .rel _ _ ⟨e, he, hx, hy⟩
    · exact .symm _ _ (.rel _ _ ⟨e, he, hy, hx⟩)
  · rintro x y ⟨e, he, hx, hy⟩
    exact .rel _ _ ⟨e, he, Or.inl ⟨hx, hy⟩⟩

/-- **The sum for two maps of ends is the Tutte polynomial.**  With all weights `1`, the sum for the
finite multigraph in which the edge `e` has the ends `s e` and `t e` is the value of the official
Tutte polynomial of this multigraph at `(a, b)`. -/
theorem endsTutteSum_one [Fintype V] [Fintype E] [DecidableEq E] (a b : R) :
    Graph.endsTutteSum a b s t (fun _ => (1, 1)) =
      aeval ![a, b] (endsGraph s t).tuttePolynomialB := by
  rw [aeval_tuttePolynomialB (Set.toFinite _) (Set.toFinite _), Graph.endsTutteSum]
  have hE : (Set.toFinite E(endsGraph s t)).toFinset = Finset.univ := by
    ext e
    simp [endsGraph]
  rw [hE, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Graph.nullity, rank_endsGraph, show E(endsGraph s t) = ((Finset.univ : Finset E) : Set E) by
    simp [endsGraph], rank_endsGraph, Finset.coe_univ, Set.univ_inter, Set.ncard_coe_finset]
  simp

end Published2.Links.Tutte
