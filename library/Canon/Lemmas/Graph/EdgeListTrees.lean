import Canon.Lemmas.Graph.EdgeListTutte
import Canon.Lemmas.Graph.TreeRank

/-!
# Spanning trees and activities of a multigraph given by an edge list

For the multigraph `Graph.Code.toGraph es` on `n` vertices, connectedness, spanning trees and the
internal and external activity of a spanning tree are expressed through the number
`Graph.edgeListComponents es A` of labels left after merging along a set `A` of edges. For a
concrete list these are found by `decide`.
-/

namespace Graph

variable {n : ℕ} (es : List (Fin n × Fin n))

/-- The subgraph of the multigraph of an edge list spanned by the positions in `A` has as many
components as labels are left after merging along these positions. -/
theorem numComponentsB_restrict_toGraph (A : Finset (Fin es.length)) :
    ((Code.toGraph es).restrict (A : Set (Fin es.length))).numComponentsB =
      edgeListComponents es A := by
  rw [numComponents_eq_natCard, natCard_connectedComponent_restrict_toGraph]

/-- The multigraph of an edge list has as many components as labels are left after merging
along all positions. -/
theorem numComponentsB_toGraph :
    (Code.toGraph es).numComponentsB = edgeListComponents es Finset.univ := by
  rw [← numComponentsB_restrict_toGraph, Finset.coe_univ]
  exact congrArg numComponentsB ((restrict_eq_self_iff _ _).2 (Set.subset_univ _)).symm

/-- The number of components of the multigraph of an edge list, counted by the sets that the
vertices reach, is the number of labels left after merging along all positions. -/
theorem numComponents_toGraph :
    (Code.toGraph es).numComponents = edgeListComponents es Finset.univ := by
  rw [numComponents_eq_numComponentsB, numComponentsB_toGraph]

/-- The cyclomatic number of the multigraph of a list of `m` edges on `n` vertices is
`m - n + c`, where `c` is the number of labels left after merging along all positions. -/
theorem cyclomaticNumber_toGraph :
    (Code.toGraph es).cyclomaticNumber =
      (es.length : ℤ) - n + edgeListComponents es Finset.univ := by
  have hE : E(Code.toGraph es).ncard = es.length := by
    show (Set.univ : Set (Fin es.length)).ncard = es.length
    rw [Set.ncard_univ, Nat.card_fin]
  have hV : V(Code.toGraph es).ncard = n := by
    show (Set.univ : Set (Fin n)).ncard = n
    rw [Set.ncard_univ, Nat.card_fin]
  rw [cyclomaticNumber, hE, hV, numComponents_toGraph]

/-- The multigraph of an edge list is connected iff merging along all positions leaves one
label. -/
theorem connected_toGraph_iff :
    (Code.toGraph es).Connected ↔ edgeListComponents es Finset.univ = 1 := by
  rw [connected_iff_numComponentsB_eq_one, numComponentsB_toGraph]

/-- A set `S` of positions spans a spanning tree of the multigraph of an edge list on `n`
vertices iff merging along `S` leaves one label and `S` has `n - 1` elements. -/
theorem isSpanningTree_restrict_toGraph_iff (S : Finset (Fin es.length)) :
    ((Code.toGraph es).restrict (S : Set (Fin es.length))).IsSpanningTree (Code.toGraph es) ↔
      edgeListComponents es S = 1 ∧ S.card + 1 = n := by
  rw [isSpanningTree_restrict_iff (G := Code.toGraph es) Set.finite_univ (Set.subset_univ _),
    numComponentsB_restrict_toGraph]
  have h : V(Code.toGraph es).ncard = n := by
    show (Set.univ : Set (Fin n)).ncard = n
    rw [Set.ncard_univ, Nat.card_fin]
  rw [h]

/-- The internal activity of a spanning tree of the multigraph of an edge list, given by the set
`S` of its positions: the number of `g ∈ S` that come before or are every position `f` for which
merging along `S` with `g` replaced by `f` leaves one label. -/
theorem internalActivity_restrict_toGraph (S : Finset (Fin es.length))
    (hT : ((Code.toGraph es).restrict (S : Set (Fin es.length))).IsSpanningTree (Code.toGraph es)) :
    (Code.toGraph es).internalActivity ((Code.toGraph es).restrict (S : Set (Fin es.length))) hT =
      (S.filter fun g => ∀ f, edgeListComponents es (insert f (S.erase g)) = 1 → g ≤ f).card := by
  have hV : V(Code.toGraph es).Finite := Set.toFinite _
  have hE : E(Code.toGraph es).Finite := Set.toFinite _
  rw [internalActivity_restrict_eq_card hV hE (Set.subset_univ _) hT]
  congr 1
  ext g
  simp only [Finset.mem_filter, numComponentsB_restrict_toGraph, Set.Finite.mem_toFinset]
  exact and_congr_right fun _ => ⟨fun h f => h f (Set.mem_univ f), fun h f _ => h f⟩

/-- The external activity of a spanning tree of the multigraph of an edge list, given by the set
`S` of its positions: the number of positions `g ∉ S` that come before every `f ∈ S` for which
merging along `S` with `f` replaced by `g` leaves one label. -/
theorem externalActivity_restrict_toGraph (S : Finset (Fin es.length))
    (hT : ((Code.toGraph es).restrict (S : Set (Fin es.length))).IsSpanningTree (Code.toGraph es)) :
    (Code.toGraph es).externalActivity ((Code.toGraph es).restrict (S : Set (Fin es.length))) hT =
      (Sᶜ.filter fun g => ∀ f ∈ S, edgeListComponents es ((insert g S).erase f) = 1 →
        g ≤ f).card := by
  have hV : V(Code.toGraph es).Finite := Set.toFinite _
  have hE : E(Code.toGraph es).Finite := Set.toFinite _
  rw [externalActivity_restrict_eq_card hV hE (Set.subset_univ _) hT]
  congr 1
  ext g
  simp only [Finset.mem_filter, numComponentsB_restrict_toGraph, Finset.mem_sdiff,
    Set.Finite.mem_toFinset, Finset.mem_compl]
  exact and_congr_left fun _ => and_iff_right (Set.mem_univ g)

end Graph
