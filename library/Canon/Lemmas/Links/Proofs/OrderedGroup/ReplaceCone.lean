import Canon.Lemmas.OrderedGroup.ConeConstructions
import Canon.Published.OrderedGroup.ReplaceCone

/-!
# Reordering a subgroup: the two forms

The new ordering of a subgroup `S` of `G` is given by a cone `Q`.  In
`Published.OrderedGroup.replaceCone P S Q` it is a set of elements of `S`, in
`LeftInvariantOrder.replaceCone P S Q` a set of elements of `G`.  We show that the two results are
equal when `Q` lies in `S`, and say exactly when they are equal for a set `Q` that does not.

## Main results

* `Published.Links.ReplaceCone.replaceCone_image`: the two sets are equal for a set `Q` of elements
  of `S`.
* `Published.Links.ReplaceCone.replaceCone_eq`: the two sets are equal for a set `Q` of elements of
  `G` that lies in `S`.
* `Published.Links.ReplaceCone.replaceCone_eq_iff`: when the two sets are equal.
-/

namespace Published.Links.ReplaceCone

variable {G : Type*} [Group G] (P : Set G) (S : Subgroup G)

/-- For a set `Q` of elements of the subgroup `S`, the cone `LeftInvariantOrder.replaceCone` of the
elements of `Q`, seen in the group, is the cone `Published.OrderedGroup.replaceCone` of `Q`. -/
theorem replaceCone_image (Q : Set S) :
    LeftInvariantOrder.replaceCone P S (Subtype.val '' Q) = OrderedGroup.replaceCone P S Q :=
  rfl

variable {P S}

/-- For any set `Q` of elements of the group, the two cones are equal exactly when the elements of
`Q` outside the subgroup lie in `P`. -/
theorem replaceCone_eq_iff {Q : Set G} :
    LeftInvariantOrder.replaceCone P S Q = OrderedGroup.replaceCone P S (Subtype.val ⁻¹' Q) ↔
      ∀ g ∈ Q, g ∉ S → g ∈ P := by
  constructor
  · intro h g hQ hS
    rcases h.subset (Or.inr hQ) with hg | ⟨q, -, rfl⟩
    · exact hg.1
    · exact absurd q.2 hS
  · refine fun h => Set.ext fun g => ⟨?_, ?_⟩
    · rintro (hg | hg)
      · exact Or.inl hg
      · by_cases hS : g ∈ S
        · exact Or.inr ⟨⟨g, hS⟩, hg, rfl⟩
        · exact Or.inl ⟨h g hg hS, hS⟩
    · rintro (hg | ⟨q, hq, rfl⟩)
      · exact Or.inl hg
      · exact Or.inr hq

/-- **The cones `LeftInvariantOrder.replaceCone` and `Published.OrderedGroup.replaceCone` agree**
for every cone `Q` of the subgroup, given as a set of elements of the group. -/
theorem replaceCone_eq {Q : Set G} (hQ : Q ⊆ S) :
    LeftInvariantOrder.replaceCone P S Q = OrderedGroup.replaceCone P S (Subtype.val ⁻¹' Q) :=
  replaceCone_eq_iff.2 fun _ hg hS => absurd (hQ hg) hS

/-- The condition on `Q` is needed: for a non-trivial group, the trivial subgroup and the set `Q` of
all elements, the cones of the empty set `P` differ. -/
theorem replaceCone_univ_ne [Nontrivial G] :
    LeftInvariantOrder.replaceCone ∅ (⊥ : Subgroup G) Set.univ ≠
      OrderedGroup.replaceCone ∅ ⊥ (Subtype.val ⁻¹' Set.univ) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact fun h => replaceCone_eq_iff.1 h g trivial hg

end Published.Links.ReplaceCone
