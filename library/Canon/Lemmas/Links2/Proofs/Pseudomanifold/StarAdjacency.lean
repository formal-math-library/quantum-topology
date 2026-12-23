/-
Largest faces around a face of a complex and the dual graph of its star.
-/
import Canon.Lemmas.Links2.Pseudomanifold.DualGraph
import Canon.Other.Proofs.Lemmas.Manifold.PL.StarConnected

/-!
# Adjacent faces around a face

`Canon.AdjAround K n s` relates two faces of dimension `n` of a complex `K` in space that contain
the face `s` and have all vertices but one in common.  When `K` has no faces of larger dimension,
this is adjacency in `Published2.Pseudomanifold.dualGraph` of the star of `s`.

## Main results

* `Published2.Links.Pseudomanifold.adjAround_iff`: the two adjacencies agree.
* `Published2.Links.Pseudomanifold.isStronglyConnected_simplexStar_iff`: the star of `s` is
  strongly connected when the faces around `s` are joined by adjacent ones.
-/

namespace Published2.Links.Pseudomanifold

open Published2.Pseudomanifold Published2.PureComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Geometry.SimplicialComplex ℝ E}
  {n : ℕ}

/-- The facets of the star of a face are the largest faces that contain it. -/
theorem mem_facets_simplexStar_iff (hK : ∀ t ∈ K.faces, t.card ≤ n + 1) (s : K.faces)
    {a : Finset E} :
    a ∈ facets (K.toPreAbstractSimplicialComplex.simplexStar s) n ↔
      a ∈ K.faces ∧ (s : Finset E) ⊆ a ∧ a.card = n + 1 := by
  constructor
  · rintro ⟨⟨-, u, hu, hsu, hau⟩, ha⟩
    obtain rfl := Finset.eq_of_subset_of_card_le hau (ha ▸ hK u hu)
    exact ⟨hu, hsu, ha⟩
  · rintro ⟨ha, hsa, hc⟩
    exact ⟨⟨K.nonempty_of_mem_faces ha, a, ha, hsa, subset_rfl⟩, hc⟩

variable [DecidableEq E]

/-- **Adjacency around a face is adjacency in the dual graph of its star**, in a complex without
faces of dimension larger than `n`. -/
theorem adjAround_iff (hK : ∀ t ∈ K.faces, t.card ≤ n + 1) (s : K.faces) {a b : Finset E} :
    Canon.AdjAround K n s a b ↔
      ∃ (ha : a ∈ facets (K.toPreAbstractSimplicialComplex.simplexStar s) n)
        (hb : b ∈ facets (K.toPreAbstractSimplicialComplex.simplexStar s) n),
        (dualGraph (K.toPreAbstractSimplicialComplex.simplexStar s) n).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [Canon.AdjAround, ← mem_facets_simplexStar_iff hK, dualGraph_adj_iff, exists_prop]

/-- The star of a face is strongly connected exactly when a face of dimension `n` contains it and
any two such faces are joined by adjacent ones. -/
theorem isStronglyConnected_simplexStar_iff (hK : ∀ t ∈ K.faces, t.card ≤ n + 1) (s : K.faces) :
    IsStronglyConnected (K.toPreAbstractSimplicialComplex.simplexStar s) n ↔
      (∃ a ∈ K.faces, (s : Finset E) ⊆ a ∧ a.card = n + 1) ∧
        ∀ a ∈ K.faces, (s : Finset E) ⊆ a → a.card = n + 1 →
          ∀ b ∈ K.faces, (s : Finset E) ⊆ b → b.card = n + 1 →
            Relation.ReflTransGen (Canon.AdjAround K n s) a b := by
  have key {a : Finset E} := mem_facets_simplexStar_iff hK s (a := a)
  rw [IsStronglyConnected, SimpleGraph.connected_iff, and_comm]
  refine and_congr ?_ ?_
  · exact nonempty_subtype.trans (exists_congr fun a => key)
  · constructor
    · intro h a ha hsa hac b hb hsb hbc
      have := (SimpleGraph.reachable_iff_reflTransGen _ _).1
        (h ⟨a, key.2 ⟨ha, hsa, hac⟩⟩ ⟨b, key.2 ⟨hb, hsb, hbc⟩⟩)
      exact this.lift Subtype.val fun x y hxy => (adjAround_iff hK s).2 ⟨x.2, y.2, hxy⟩
    · rintro h ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨h1, h2, h3⟩ := key.1 ha
      obtain ⟨h4, h5, h6⟩ := key.1 hb
      have hr := h a h1 h2 h3 b h4 h5 h6
      rw [SimpleGraph.reachable_iff_reflTransGen]
      induction hr with
      | refl => exact .refl
      | tail _ hcb ih =>
        obtain ⟨hc, hb', hadj⟩ := (adjAround_iff hK s).1 hcb
        obtain ⟨h7, h8, h9⟩ := key.1 hc
        exact (ih hc h7 h8 h9).tail hadj

end Published2.Links.Pseudomanifold
