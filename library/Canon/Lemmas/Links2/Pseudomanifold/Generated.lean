import Canon.Lemmas.Links2.PureComplex
import Canon.Published2.Pseudomanifold.Basic
import Canon.Published2.Pseudomanifold.WithBoundary

/-!
# Pseudomanifolds given by their facets

A family of sets with `n + 1` elements generates a pseudomanifold when every set of `n` vertices of
a member lies in exactly two members, and a pseudomanifold with boundary when every set of `n`
vertices lies in at most two members.
-/

namespace Published2.Pseudomanifold

open SimplicialComplex PureComplex

variable {V : Type*} {T : Set (Finset V)} {n : ℕ}

/-- The pseudomanifolds that are given by their facets. -/
theorem isPseudomanifold_generatedBy_iff (hT : ∀ t ∈ T, t.card = n + 1) :
    IsPseudomanifold (generatedBy T) n ↔
      ∀ r : Finset V, r.card = n → (∃ t ∈ T, r ⊆ t) → {t ∈ T | r ⊆ t}.encard = 2 := by
  have h2 {S : Set (Finset V)} : S.ncard = 2 ↔ S.encard = 2 :=
    Set.ncard_eq_two.trans Set.encard_eq_two.symm
  refine ⟨fun h r hr hrT => ?_, fun h => ⟨isPure_generatedBy hT, fun r hr => ?_⟩⟩
  · have h := h2.1 (h.ncard_facets r ⟨(facets_generatedBy hT).symm ▸ hrT, hr⟩)
    rwa [facets_generatedBy hT] at h
  · rw [ridges, facets_generatedBy hT] at hr
    rw [h2, facets_generatedBy hT]
    exact h r hr.2 hr.1

/-- The pseudomanifolds with boundary that are given by their facets. -/
theorem isPseudomanifoldWithBoundary_generatedBy_iff (hT : ∀ t ∈ T, t.card = n + 1) :
    IsPseudomanifoldWithBoundary (generatedBy T) n ↔
      ∀ r : Finset V, r.card = n → {t ∈ T | r ⊆ t}.encard ≤ 2 := by
  refine ⟨fun h r hr => ?_, fun h => ⟨isPure_generatedBy hT, fun r hr => ?_⟩⟩
  · rcases {t ∈ T | r ⊆ t}.eq_empty_or_nonempty with h0 | ⟨t, ht⟩
    · rw [h0, Set.encard_empty]
      exact zero_le
    · have h := h.encard_facets_le r ⟨⟨t, (facets_generatedBy hT).ge ht.1, ht.2⟩, hr⟩
      rwa [facets_generatedBy hT] at h
  · rw [facets_generatedBy hT]
    exact h r hr.2

end Published2.Pseudomanifold
