/-
Two ways to say that a group is locally indicable.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.LocallyIndicable
import Canon.Published2.OrderedGroup.LocallyIndicable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Torsion

/-!
# Locally indicable groups by non-zero maps to the integers

The proofs about amalgams call a group locally indicable when each of its non-trivial finitely
generated subgroups has a non-zero map to the integers, and the published definition asks for a
map onto the integers.  The image of a non-zero map is an infinite cyclic group, so both say the
same of every group.

## Main results

* `Published2.Links.OrderedGroup.isIndicable_iff_exists_ne_one`
* `Published2.Links.OrderedGroup.isLocallyIndicable_iff`
-/

namespace Published2.Links.OrderedGroup

open Published2.OrderedGroup

variable {G : Type*} [Group G]

/-- A group is indicable exactly when it has a non-zero map to the integers. -/
theorem isIndicable_iff_exists_ne_one :
    IsIndicable G ↔ ∃ f : G →* Multiplicative ℤ, f ≠ 1 := by
  refine ⟨fun ⟨f, hf⟩ => ⟨f, ?_⟩, fun ⟨f, hf⟩ => ?_⟩
  · rintro rfl
    obtain ⟨g, hg⟩ := hf (Multiplicative.ofAdd 1)
    rw [MonoidHom.one_apply] at hg
    exact absurd hg (by decide)
  · have : Nontrivial f.range :=
      (Subgroup.nontrivial_iff_ne_bot _).2 fun h => hf (f.range_eq_bot_iff.1 h)
    have : Infinite f.range := not_finite_iff_infinite.1 fun _ =>
      not_isMulTorsion_of_isMulTorsionFree (G := f.range) isMulTorsion_of_finite
    have e := intCyclicMulEquiv (G := f.range)
    exact ⟨e.symm.toMonoidHom.comp f.rangeRestrict,
      e.symm.surjective.comp f.rangeRestrict_surjective⟩

/-- A group is locally indicable in the sense of the proofs about amalgams exactly when it is
locally indicable. -/
theorem isLocallyIndicable_iff :
    TreeSpelling.IsLocallyIndicable G ↔ IsLocallyIndicable G :=
  ⟨fun h H hH hfg => isIndicable_iff_exists_ne_one.2 (h H hfg hH),
    fun h H hfg hH => isIndicable_iff_exists_ne_one.1 (h H hH hfg)⟩

end Published2.Links.OrderedGroup
