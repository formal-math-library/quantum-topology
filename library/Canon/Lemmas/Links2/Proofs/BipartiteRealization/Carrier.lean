import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Lemmas.Topology.BipartiteRealization
import Canon.Published2.InducedSubcomplex
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# The space of a part of a bipartite graph

`BipartiteRealization.carrier r S` is the space of the part on the vertices `S` of the graph of a
relation `r` between two finite types. It is the standard geometric realisation of a simplicial
complex of dimension one: the full subcomplex on `S` of the complex of the graph.

## Main results

* `Published2.Links.BipartiteRealization.carrier_eq`: the two spaces agree.
-/

open Set Geometry.SimplicialComplex

namespace Published2.Links.BipartiteRealization

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {r : α → β → Prop} {S : Set (α ⊕ β)}

/-- The graph of a relation between two types: an edge joins each two elements that are related. -/
def graph (r : α → β → Prop) : SimpleGraph (α ⊕ β) :=
  SimpleGraph.fromEdgeSet {e | ∃ a b, r a b ∧ s(.inl a, .inr b) = e}

/-- The simplicial complex of the part on `S` of the graph of a relation: its simplices are the
vertices in `S` and the edges with both ends in `S`. -/
def complex (r : α → β → Prop) (S : Set (α ⊕ β)) : PreAbstractSimplicialComplex (α ⊕ β) :=
  inducedSubcomplex
    (Geometry.AbstractSimplicialComplex.ofSimpleGraph (graph r)).toPreAbstractSimplicialComplex S

/-- A nonempty set is a simplex of the part on `S` exactly when it has at most one element in each
of the two types, these are related, and all lie in `S`. -/
theorem mem_faces_complex {s : Finset (α ⊕ β)} (hs : s.Nonempty) :
    s ∈ (complex r S).faces ↔ (∀ a a', .inl a ∈ s → .inl a' ∈ s → a = a') ∧
      (∀ b b', .inr b ∈ s → .inr b' ∈ s → b = b') ∧
        (∀ a b, .inl a ∈ s → .inr b ∈ s → r a b) ∧ ∀ v ∈ s, v ∈ S := by
  constructor
  · rintro ⟨⟨v, rfl⟩ | ⟨e, he, rfl⟩, hS⟩
    · obtain a | b := v <;> exact ⟨by simp, by simp, by simp, fun v hv => hS hv⟩
    · rw [graph, SimpleGraph.edgeSet_fromEdgeSet] at he
      obtain ⟨⟨a, b, hab, rfl⟩, -⟩ := he
      exact ⟨by simp, by simp, by simpa using hab, fun v hv => hS hv⟩
  · rintro ⟨hα, hβ, hr, hS⟩
    refine ⟨?_, hS⟩
    by_cases h : ∃ a b, .inl a ∈ s ∧ .inr b ∈ s
    · obtain ⟨a, b, ha, hb⟩ := h
      refine .inr ⟨s(.inl a, .inr b), ?_, ?_⟩
      · rw [graph, SimpleGraph.edgeSet_fromEdgeSet]
        exact ⟨⟨a, b, hr a b ha hb, rfl⟩, by simp⟩
      · ext (a' | b')
        · simpa using ⟨fun h => h ▸ ha, fun h => hα a' a h ha⟩
        · simpa using ⟨fun h => h ▸ hb, fun h => hβ b' b h hb⟩
    · push Not at h
      obtain ⟨a | b, hv⟩ := hs
      · refine .inl ⟨.inl a, Finset.eq_singleton_iff_unique_mem.2 ⟨hv, ?_⟩⟩
        rintro (a' | b) hb
        · rw [hα a' a hb hv]
        · exact absurd hb (h a b hv)
      · refine .inl ⟨.inr b, Finset.eq_singleton_iff_unique_mem.2 ⟨hv, ?_⟩⟩
        rintro (a | b') ha
        · exact absurd hv (h a b ha)
        · rw [hβ b' b ha hv]

variable [Fintype α] [Fintype β]

/-- **The space of a part of a bipartite graph is a geometric realisation.** For every relation `r`
between two finite types and every set `S` of vertices, the weights in
`BipartiteRealization.carrier r S` are the points of the standard realisation of the simplicial
complex that the part on `S` of the graph forms. -/
theorem carrier_eq (r : α → β → Prop) (S : Set (α ⊕ β)) :
    _root_.BipartiteRealization.carrier r S = (⇑) '' (complex r S).realization.space := by
  have key (y : α ⊕ β →₀ ℝ) :
      ⇑y ∈ _root_.BipartiteRealization.carrier r S ↔ y ∈ (complex r S).realization.space := by
    have hsum : coordSum (α ⊕ β) y = ∑ v, y v := coordSum_eq_sum (by simp)
    rw [mem_space_onFinsupp_iff_support, hsum, ← and_assoc]
    refine and_congr_right fun hy => ?_
    have hne : y.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
      rintro rfl
      simpa using hy.2
    simp [mem_faces_complex hne]
  ext z
  refine ⟨fun hz => ⟨Finsupp.equivFunOnFinite.symm z, (key _).1 ?_, ?_⟩, ?_⟩
  · simpa using hz
  · simp
  · rintro ⟨y, hy, rfl⟩
    exact (key y).2 hy

end Published2.Links.BipartiteRealization
