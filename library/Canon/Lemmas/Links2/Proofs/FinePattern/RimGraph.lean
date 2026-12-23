/-
The links of the points and edges of a complex of edges and triangles, and its boundary edges.
-/
import Canon.Lemmas.Combinatorics.FinePattern.RimCycles
import Canon.Lemmas.Links2.Proofs.FinePattern.Cocycle
import Canon.Lemmas.Links3.SimplicialComplex.OneSkeleton
import Canon.Published2.Pseudomanifold.Boundary
import Canon.Published3.SimplicialComplex.OneSkeleton

/-!
# Links and boundary edges of a complex of edges and triangles

The proofs give a two-dimensional complex by the set `K` of its edges and triangles.  The triangles
on an edge are the points of the link of this edge in the simplicial complex of `K`, the graph at a
point is the 1-skeleton of the link of this point, and the graph of the edges in one triangle
consists of the boundary edges.

## Main results

* `Published2.Links.FinePattern.trianglesAt_eq`
* `Published2.Links.FinePattern.exists_linkGraph_iso`
* `Published2.Links.FinePattern.rimGraph_adj_iff`
-/

namespace Published2.Links.FinePattern

open _root_.FinePattern (IsClosedComplex linkGraph rimGraph trianglesAt)

variable {V : Type*} [DecidableEq V] {K : Set (Finset V)} (hK : IsClosedComplex K)

/-- **The triangles on an edge are the points of its link**, for every set `K` of edges and
triangles that contains the sides of its triangles, and all points `a` and `c`. -/
theorem trianglesAt_eq (a c : V) :
    trianglesAt K a c =
      ((complex K hK).toPreAbstractSimplicialComplex.link {a, c}).vertices := by
  ext d
  change _ ∧ _ ∧ _ ↔ ({d} : Finset V).Nonempty ∧ Disjoint {d} {a, c} ∧ {d} ∪ {a, c} ∈ complex K hK
  have h : ({d} : Finset V) ∪ {a, c} = {a, c, d} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [h, Finset.disjoint_singleton_left]
  simp only [Finset.singleton_nonempty, true_and, Finset.mem_insert, Finset.mem_singleton, not_or,
    and_assoc]
  refine and_congr_right fun hda => and_congr_right fun hdc => ?_
  by_cases hac : a = c
  · subst hac
    simpa using (pair_mem_complex (hK := hK) (Ne.symm hda)).symm
  · exact (triple_mem_complex hac (Ne.symm hda) (Ne.symm hdc)).symm

/-- **The graph at a point is the 1-skeleton of its link**, for every set `K` of edges and triangles
that contains the sides of its triangles, and every point `a`: the identity on the points is an
isomorphism of graphs. -/
theorem exists_linkGraph_iso (a : V) :
    ∃ e : linkGraph K a ≃g
        Published3.SimplicialComplex.oneSkeleton
          ((complex K hK).toPreAbstractSimplicialComplex.link {a}),
      ∀ c, (e c : V) = c := by
  have h (c : V) : a ≠ c ∧ {a, c} ∈ K ↔
      c ∈ ((complex K hK).toPreAbstractSimplicialComplex.link {a}).vertices := by
    change _ ↔ ({c} : Finset V).Nonempty ∧ Disjoint {c} {a} ∧ {c} ∪ {a} ∈ complex K hK
    rw [Finset.disjoint_singleton, Finset.union_comm, ne_comm]
    simp only [Finset.singleton_nonempty, true_and]
    exact and_congr_right fun hca => (pair_mem_complex (Ne.symm hca)).symm
  refine ⟨⟨Equiv.subtypeEquivRight h, fun {c d} =>
    (Published3.SimplicialComplex.oneSkeleton_adj_iff _ _).trans ?_⟩, fun c => rfl⟩
  change _ ≠ _ ∧ ({c.1, d.1} : Finset V).Nonempty ∧ Disjoint {c.1, d.1} {a} ∧
    {c.1, d.1} ∪ {a} ∈ complex K hK ↔ c ≠ d ∧ {a, c.1, d.1} ∈ K
  refine (and_congr_left' (Equiv.injective (Equiv.subtypeEquivRight h)).ne_iff).trans
    (and_congr_right fun hcd => ?_)
  rw [Finset.disjoint_singleton_right, Finset.union_comm]
  have h3 := triple_mem_complex (hK := hK) c.2.1 d.2.1 (Subtype.coe_ne_coe.2 hcd)
  exact ⟨fun h => h3.1 h.2.2, fun h => ⟨Finset.insert_nonempty _ _, by simp [c.2.1, d.2.1], h3.2 h⟩⟩

/-- **The edges in one triangle are the boundary edges**, for every set `K` of edges and triangles
that contains the sides of its triangles. -/
theorem rimGraph_adj_iff (a c : V) :
    (rimGraph K).Adj a c ↔ a ≠ c ∧
      {a, c} ∈ Pseudomanifold.boundary (complex K hK).toPreAbstractSimplicialComplex 2 := by
  refine and_congr_right fun hac => ?_
  have h2 := Finset.card_pair hac
  have hu (d : V) : d ∈ trianglesAt K a c ↔
      d ∉ ({a, c} : Finset V) ∧ insert d {a, c} ∈ complex K hK := by
    rw [trianglesAt_eq hK, Finset.insert_eq, ← Finset.disjoint_singleton_left]
    exact and_iff_right (Finset.singleton_nonempty d)
  rw [Set.ncard_eq_one, ← pair_mem_complex (hK := hK) hac]
  constructor
  · rintro ⟨hmem, d, hd⟩
    have hd' := (hu d).1 (hd ▸ rfl)
    refine ⟨Finset.insert_nonempty _ _, {a, c}, hmem, subset_rfl, h2, insert d {a, c},
      ⟨hd'.2, Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem hd'.1, h2]⟩, ?_⟩
    rintro u ⟨hu1, hu2, hu3⟩
    obtain ⟨e, he, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hu2, by rw [h2, hu3]⟩
    have h : e ∈ ({d} : Set V) := hd ▸ (hu e).2 ⟨he, hu1⟩
    rw [Set.mem_singleton_iff.1 h]
  · rintro ⟨-, t, ht, hsub, ht2, u, ⟨hu1, hu2, hu3⟩, huniq⟩
    obtain rfl := Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨d, hd, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hu2, by rw [h2, hu3]⟩
    refine ⟨ht, d, Set.eq_singleton_iff_unique_mem.2 ⟨(hu d).2 ⟨hd, hu1⟩, fun e he => ?_⟩⟩
    have he' := (hu e).1 he
    have := huniq _ ⟨he'.2, Finset.subset_insert _ _,
      by rw [Finset.card_insert_of_notMem he'.1, h2]⟩
    exact (Finset.mem_insert.1 (this ▸ Finset.mem_insert_self e _)).resolve_right he'.1

end Published2.Links.FinePattern
