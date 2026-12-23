/-
Subgroups of a graded abelian group that are the sum of their homogeneous parts.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Subgroups that are the sum of their homogeneous parts

For a family `grade` of additive subgroups of an abelian group `M` and a subgroup `L`, the
condition `L ≤ ⨆ e, L ⊓ grade e` says that `L` is the sum of its homogeneous parts.  When
`grade` is an internal direct sum this is the usual notion of a homogeneous subgroup, in both
of its usual forms:

* `Grid.le_iSup_inf_grade_iff_isHomogeneous`: it is Mathlib's `SetLike.IsHomogeneous`, every
  homogeneous component of an element of `L` lies in `L`;
* `Grid.le_iSup_inf_grade_iff`: whenever a finite sum of homogeneous elements of
  distinct degrees lies in `L`, every summand lies in `L`.
-/

open DirectSum

namespace Grid

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]

/-- A subgroup is the sum of its homogeneous parts exactly when it is homogeneous: it contains
every homogeneous component of each of its elements. -/
theorem le_iSup_inf_grade_iff_isHomogeneous (grade : ι → AddSubgroup M) [Decomposition grade]
    (L : AddSubgroup M) : L ≤ ⨆ e, L ⊓ grade e ↔ SetLike.IsHomogeneous grade L := by
  classical
  constructor
  · intro h e x hx
    refine AddSubgroup.iSup_induction (C := fun x => (decompose grade x e : M) ∈ L) _ (h hx)
      (fun i y hy => ?_) ?_ fun x y hx hy => ?_
    · by_cases hie : i = e
      · subst hie
        rw [decompose_of_mem_same grade hy.2]
        exact hy.1
      · rw [decompose_of_mem_ne grade hy.2 hie]
        exact L.zero_mem
    · simp
    · simpa using L.add_mem hx hy
  · intro h x hx
    rw [← sum_support_decompose grade x]
    exact sum_mem fun e _ => AddSubgroup.mem_iSup_of_mem e ⟨h e hx, (decompose grade x e).2⟩

/-- A subgroup is the sum of its homogeneous parts exactly when, for every finite sum of
homogeneous elements of distinct degrees that lies in it, each summand lies in it. -/
theorem le_iSup_inf_grade_iff {grade : ι → AddSubgroup M} (hgrade : IsInternal grade)
    (L : AddSubgroup M) :
    L ≤ ⨆ e, L ⊓ grade e ↔
      ∀ c : ι →₀ M, (∀ e, c e ∈ grade e) → (c.sum fun _ m => m) ∈ L → ∀ e, c e ∈ L := by
  classical
  let _ := hgrade.chooseDecomposition
  rw [le_iSup_inf_grade_iff_isHomogeneous]
  constructor
  · intro h c hc hL e
    have key : (decompose grade (c.sum fun _ m => m) e : M) = c e := by
      rw [Finsupp.sum, decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
        Finset.sum_eq_single e]
      · exact decompose_of_mem_same grade (hc e)
      · exact fun i _ hie => decompose_of_mem_ne grade (hc i) hie
      · intro he
        rw [Finsupp.notMem_support_iff.1 he]
        simp
    rw [← key]
    exact h e hL
  · intro h e x hx
    let c : ι →₀ M := Finsupp.onFinset (decompose grade x).support
      (fun e => (decompose grade x e : M)) fun i hi => by
        rw [DFinsupp.mem_support_iff]
        exact fun h0 => hi (by rw [h0]; rfl)
    have hsum : (c.sum fun _ m => m) = x := by
      rw [Finsupp.onFinset_sum _ fun _ => rfl]
      exact sum_support_decompose grade x
    exact h c (fun e => (decompose grade x e).2) (hsum ▸ hx) e

end Grid
