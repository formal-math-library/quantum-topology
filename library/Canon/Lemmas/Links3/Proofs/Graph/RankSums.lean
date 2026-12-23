import Canon.Lemmas.Graph.TutteActivities
import Canon.Lemmas.Graph.TwoWeightSum

/-!
# Cycle counts are nullities, rank sums are Tutte polynomials

The two-weight sum of an edge list counts, edge by edge, the pairs that join two vertices with the
same label: `Graph.cycleCount`. The spanning tree expansion of the Tutte polynomial works with the
rank generating sum of a rank function on a finite set: `Graph.rankSum`. Here the first number is
the nullity of a multigraph, and the second sum, for the rank of a finite multigraph, is a value of
its Tutte polynomial.

## Main results

* `Published3.Links.RankSums.cycleCount_edgeListSelect`: the number of edges of a set that close a
  cycle, read one after the other, is the nullity of the set.
* `Published3.Links.RankSums.cycleCount_eq_nullity`: the number of pairs that close a cycle, from
  any labelling, is the nullity of the multigraph on the labels.
* `Published3.Links.RankSums.rankSum_rank`: the rank generating sum of a finite multigraph at `x`
  and `y` is the value of its Tutte polynomial.
-/

namespace Published3.Links.RankSums

open Graph

section CycleCount

variable {α : Type*} [DecidableEq α]

/-- **Nullity of a set of edges.** Of the edges of a set, read one after the other in the order of
the edge list, as many close a cycle as the nullity of the set says. -/
theorem cycleCount_edgeListSelect {n : ℕ} (es : List (Fin n × Fin n))
    (A : Finset (Fin es.length)) :
    cycleCount id (edgeListSelect es A) = (Code.toGraph es).nullity (A : Set (Fin es.length)) := by
  rw [nullity_toGraph, sub_edgeListComponents_eq_mergeCount, ← length_edgeListSelect es A,
    ← mergeCount_add_cycleCount id, Nat.add_sub_cancel_left]

/-- Pairs of vertices close as many cycles, from the labelling `m ∘ l`, as the pairs of their labels
under `l` do from the labelling `m`. -/
theorem cycleCount_comp (m l : α → α) (ps : List (α × α)) :
    cycleCount (m ∘ l) ps = cycleCount m (ps.map (Prod.map l l)) := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    rw [cycleCount, List.map_cons, cycleCount, ← ih]
    rfl

/-- **Nullity of a multigraph.** The number of pairs of a list that close a cycle, from a labelling
`l` of any set of vertices, is the nullity of the multigraph whose edges join the labels of the
entries of the pairs; `φ` numbers these labels. -/
theorem cycleCount_eq_nullity {n : ℕ} (l : α → α) (ps : List (α × α)) (φ : α → Fin n)
    (hφ : Set.InjOn φ {x | ∃ p ∈ ps, x = l p.1 ∨ x = l p.2}) :
    cycleCount l ps =
      (Code.toGraph (ps.map (Prod.map (φ ∘ l) (φ ∘ l)))).nullity Set.univ := by
  have h1 := cycleCount_comp id l ps
  have h2 := mergeCount_map hφ (ps.map (Prod.map l l)) (fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact ⟨⟨p, hp, Or.inl rfl⟩, ⟨p, hp, Or.inr rfl⟩⟩) id id (fun _ h => h) fun _ _ => rfl
  have h3 := mergeCount_add_cycleCount id (ps.map (Prod.map l l))
  have h4 := mergeCount_add_cycleCount id ((ps.map (Prod.map l l)).map (Prod.map φ φ))
  have h5 : edgeListSelect (ps.map (Prod.map (φ ∘ l) (φ ∘ l))) Finset.univ =
      (ps.map (Prod.map l l)).map (Prod.map φ φ) := by
    rw [edgeListSelect, List.filter_eq_self.2 fun i _ => by simp, List.map_map]
    exact List.map_getElem_finRange _
  rw [← Finset.coe_univ, ← cycleCount_edgeListSelect, h5]
  rw [List.length_map] at h4
  have h6 : cycleCount l ps = cycleCount id (ps.map (Prod.map l l)) := h1
  omega

end CycleCount

section RankSum

open MvPolynomial

variable {α β : Type*} {R : Type*} [CommRing R]

/-- **The Tutte polynomial.** For the rank of a finite multigraph, the rank generating sum at `x`
and `y` is the value of the Tutte polynomial. -/
theorem rankSum_rank {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite) (x y : R) :
    rankSum (fun A : Finset β => G.rank (A : Set β)) hE.toFinset x y =
      aeval ![x, y] G.tuttePolynomialB := by
  rw [tuttePolynomial_eq_sum hV hE, rankSum, map_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAE : (A : Set β) ⊆ E(G) := by
    rw [← hE.coe_toFinset]
    exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hA)
  rw [nullity, Set.inter_eq_self_of_subset_right hAE, Set.ncard_coe_finset, hE.coe_toFinset]
  simp

end RankSum

end Published3.Links.RankSums
