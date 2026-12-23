import Canon.Published2.Pseudomanifold.Basic

/-!
# Neighbours in the dual graph

Two facets of a complex of dimension `n` are neighbours in its dual graph exactly when they have `n`
vertices in common, that is, all but one.
-/

namespace Published2.Pseudomanifold

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {n : ℕ}

/-- Two different sets with `n + 1` elements that contain a common set with `n` elements have
exactly these elements in common. -/
theorem inter_eq_of_card {s t r : Finset V} (hs : s.card = n + 1) (ht : t.card = n + 1)
    (hst : s ≠ t) (hr : r.card = n) (hrs : r ⊆ s) (hrt : r ⊆ t) : s ∩ t = r := by
  refine (Finset.eq_of_subset_of_card_le (Finset.subset_inter hrs hrt) ?_).symm
  have h : (s ∩ t).card < s.card := Finset.card_lt_card ⟨Finset.inter_subset_left, fun h =>
    hst (Finset.eq_of_subset_of_card_le (h.trans Finset.inter_subset_right) (ht.trans hs.symm).le)⟩
  omega

/-- Two facets are neighbours in the dual graph exactly when they have `n` vertices in common. -/
theorem dualGraph_adj_iff (s t : PureComplex.facets K n) :
    (dualGraph K n).Adj s t ↔ (s.1 ∩ t.1).card = n := by
  constructor
  · rintro ⟨hst, r, hr, hrs, hrt⟩
    rw [inter_eq_of_card s.2.2 t.2.2 (fun h => hst (Subtype.ext h)) hr.2 hrs hrt]
    exact hr.2
  · refine fun h => ⟨fun hst => ?_, s.1 ∩ t.1, ⟨⟨s, s.2, Finset.inter_subset_left⟩, h⟩,
      Finset.inter_subset_left, Finset.inter_subset_right⟩
    rw [hst, Finset.inter_self, t.2.2] at h
    omega

end Published2.Pseudomanifold
