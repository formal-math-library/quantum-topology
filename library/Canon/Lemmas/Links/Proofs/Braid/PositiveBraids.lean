import Canon.Garside.Basic
import Canon.Lemmas.Braid.PositiveLattice
import Canon.Published.Braid.PositiveBraidEquiv

/-!
# Positive braids

The positive braids form a submonoid of the braid group that is isomorphic to the monoid with
Artin's presentation.  We compare two forms of this isomorphism, of the generators of the submonoid
and of the length of a positive braid.

## Main results

* `positiveEquiv_eq`: the two isomorphisms are equal.
* `posGen_eq`: the generators of the submonoid are the images of those of the presented monoid.
* `posLen_eq`: the length of a positive braid is its least word length.
-/

namespace Published.Links.PositiveBraids

open _root_.Braid

/-- The isomorphism `Braid.positiveEquiv` from the presented monoid to the submonoid of positive
braids is `Published.Braid.positiveBraidEquiv`. -/
theorem positiveEquiv_eq (n : ℕ) : positiveEquiv n = Published.Braid.positiveBraidEquiv n :=
  MulEquiv.ext fun _ => Subtype.ext rfl

/-- The generators `Braid.posGen` of the submonoid of positive braids are the images of the
generators `Braid.PositiveBraidMonoid.σ` of the presented monoid under the isomorphism of the
two. -/
theorem posGen_eq (m : ℕ) (i : Fin m) :
    posGen m i = Published.Braid.positiveBraidEquiv (m + 1)
      (PositiveBraidMonoid.σ (n := m + 1) i) :=
  Subtype.ext (PositiveBraidMonoid.toBraidGroup_σ (n := m + 1) i).symm

/-- The exponent sum of a product of Artin generators is the number of factors. -/
theorem toAdd_exponentSum_prod {n : ℕ} (l : List (BraidGroup n))
    (hl : ∀ y ∈ l, y ∈ Set.range (BraidGroup.σ (n := n))) :
    Multiplicative.toAdd (BraidGroup.exponentSum n l.prod) = l.length := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨i, rfl⟩ := hl y (by simp)
    rw [List.prod_cons, BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_σ,
      ih fun z hz => hl z (List.mem_cons_of_mem _ hz), List.length_cons]
    push_cast
    ring

/-- The length `Braid.posLen` of a positive braid is its length `Garside.positiveLength` as a
product of Artin generators. -/
theorem posLen_eq (m : ℕ) (x : positiveSubmonoid (m + 1)) :
    posLen m x = Garside.positiveLength
      (Set.range (BraidGroup.σ (n := m + 1))) (x : BraidGroup (m + 1)) := by
  have h : {k : ℕ | ∃ l : List (BraidGroup (m + 1)), l.length = k ∧
      (∀ y ∈ l, y ∈ Set.range (BraidGroup.σ (n := m + 1))) ∧
        l.prod = x} = {posLen m x} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
    · obtain ⟨w, hw⟩ := exists_prod_posGen m x
      have hw' : (w.map (BraidGroup.σ (n := m + 1))).prod = x := by
        rw [← hw, Submonoid.coe_list_prod, List.map_map]
        rfl
      have hmem : ∀ y ∈ w.map (BraidGroup.σ (n := m + 1)),
          y ∈ Set.range (BraidGroup.σ (n := m + 1)) := fun y hy => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        exact ⟨i, rfl⟩
      refine ⟨_, ?_, hmem, hw'⟩
      rw [posLen, ← hw', toAdd_exponentSum_prod _ hmem, Int.toNat_natCast]
    · rintro k ⟨l, rfl, hl, hx⟩
      rw [posLen, ← hx, toAdd_exponentSum_prod l hl, Int.toNat_natCast]
  rw [Garside.positiveLength, h, csInf_singleton]

end Published.Links.PositiveBraids
