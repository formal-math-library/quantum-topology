import Canon.Lemmas.TorusTheorem.Cut
import Canon.Published2.AlmostInvariant

/-!
# Cuts of a set on which a group acts

The proof of the torus theorem works with the cuts, for a subgroup, of a set on which a group acts.
They are the subsets that are almost invariant over the subgroup.

## Main results

* `Published2.Links.TorusTheorem.isCut_iff`
-/

open Set
open scoped Pointwise

namespace Published2.Links.TorusTheorem

/-- **Cuts are almost invariant subsets.** For every subgroup `H` of a group `G` and every subset
`Z` of a set on which `G` acts, `Z` is a cut for `H` in the sense of the proofs exactly when it is
almost invariant over `H`. -/
theorem isCut_iff {G W : Type*} [Group G] [MulAction G W] (H : Subgroup G) (Z : Set W) :
    _root_.TorusTheorem.IsCut H Z ↔ AlmostInvariant.IsAlmostInvariant H Z := by
  constructor
  · refine fun h => ⟨fun g hg => h.smul_eq hg, fun x y => ?_⟩
    obtain ⟨F, hF⟩ := h.2 x y
    exact ⟨F, F.finite_toSet, fun g hg => (hF g fun he => hg.2 (he.1 hg.1)).elim fun f hf =>
      ⟨g * f⁻¹, hf.2, f, hf.1, inv_mul_cancel_right g f⟩⟩
  · refine fun h => ⟨fun g hg w => ?_, fun x y => ?_⟩
    · conv_lhs => rw [← h.smul_eq g hg]
      exact smul_mem_smul_set_iff
    · obtain ⟨F, hF, hxy⟩ := h.isHFinite x y
      obtain ⟨F', hF', hyx⟩ := h.isHFinite y x
      refine ⟨(hF.union hF').toFinset, fun g hg => ?_⟩
      have hmem : g ∈ (H : Set G) * (F ∪ F') := by
        rw [mul_union]
        by_cases hx : g • x ∈ Z
        · exact Or.inl (hxy ⟨hx, fun hy => hg (iff_of_true hx hy)⟩)
        · exact Or.inr (hyx ⟨by_contra fun hy => hg (iff_of_false hx hy), hx⟩)
      obtain ⟨h, hh, f, hf, rfl⟩ := hmem
      exact ⟨f, (hF.union hF').mem_toFinset.2 hf, by simpa using hh⟩

end Published2.Links.TorusTheorem
