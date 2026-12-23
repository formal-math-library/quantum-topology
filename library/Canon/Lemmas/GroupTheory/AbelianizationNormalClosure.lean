/-
Normal generators of a group generate its abelianisation.
-/
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Normal generators and the abelianised group

If a family of elements normally generates a group, every element is a product of conjugates of
these elements and of their inverses; in the abelianised group a conjugate has the class of the
element itself, so the classes of the family generate the abelianised group.

This is used for the meridians of a link: they normally generate the group of the link, hence
their classes generate its first homology.
-/

/-- **Normal generators generate the abelianisation.**  If the normal closure of a set of
elements of a group is the whole group, their classes generate the abelianised group. -/
theorem Abelianization.closure_range_of_eq_top_of_normalClosure_eq_top {G ι : Type*} [Group G]
    (μ : ι → G) (h : Subgroup.normalClosure (Set.range μ) = ⊤) :
    Subgroup.closure (Set.range fun k => Abelianization.of (μ k)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hle : Subgroup.normalClosure (Set.range μ) ≤
      (Subgroup.closure (Set.range fun k => Abelianization.of (μ k))).comap Abelianization.of :=
    Subgroup.normalClosure_le_normal (by
      rintro _ ⟨k, rfl⟩
      exact Subgroup.subset_closure ⟨k, rfl⟩)
  exact hle (h ▸ Subgroup.mem_top g)
