/-
The group algebra of a subgroup inside the group von Neumann algebra, in two versions.
-/
import Canon.Lemmas.Links2.Proofs.Subfactor.GroupAlgebra
import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteGroup

/-!
# The group algebra inside the group von Neumann algebra

The proofs about hyperfinite groups use the linear span of the translations by the elements of a
subgroup.  It is the official group algebra of the subgroup, the star subalgebra that these
translations generate.

## Main result

* `Published2.Links.GroupAlgebra.groupAlgebra_eq`
-/

namespace Published2.Links.GroupAlgebra

/-- The star subalgebra that the elements of a subgroup generate in the group von Neumann algebra is
the linear span of the translations by these elements. -/
theorem groupAlgebra_eq {G : Type*} [Group G] (K : Subgroup G) :
    GroupVonNeumann.groupAlgebra K = Canon.GroupAlgebra.spanSubalgebra K := by
  refine le_antisymm (StarAlgebra.adjoin_le ?_) fun x hx => ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact Canon.GroupAlgebra.leftRegular_mem_spanSubalgebra hg
  · have h : Submodule.span ℂ (Canon.GroupAlgebra.leftRegular G '' K) ≤
        (Subalgebra.toSubmodule (GroupVonNeumann.groupAlgebra K).toSubalgebra).map
          (GroupVonNeumann.algebra G).toStarSubalgebra.subtype.toAlgHom.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨_, StarAlgebra.subset_adjoin ℂ _ ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h hx
    exact (show y = x from Subtype.ext hyx) ▸ hy

end Published2.Links.GroupAlgebra
