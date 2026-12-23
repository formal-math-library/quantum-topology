/-
Internal direct sums in a finite product of abelian groups.
-/
import Canon.Lemmas.GradedModule.Internal
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.BigOperators.Pi

/-!
# Internal direct sums in a finite product

A finite product of abelian groups, each of them the internal direct sum of a family of
subgroups indexed by the same type, is the internal direct sum of the products of the
subgroups.
-/

open DirectSum

namespace GradedModule

variable {ι : Type*} [DecidableEq ι]

/-- The product over a finite type `κ` of internal direct sums of additive subgroups is an
internal direct sum of the product group: the summand of `i` consists of the families whose
members all lie in the summand of `i`. -/
theorem isInternal_pi {κ : Type*} [Finite κ] {G : κ → Type*} [∀ k, AddCommGroup (G k)]
    {ℳ : ∀ k, ι → AddSubgroup (G k)} (hℳ : ∀ k, IsInternal (ℳ k)) :
    IsInternal (fun i => AddSubgroup.pi Set.univ fun k => ℳ k i) := by
  classical
  cases nonempty_fintype κ
  rw [isInternal_addSubgroup_iff]
  have h := fun k => (isInternal_addSubgroup_iff (ℳ k)).1 (hℳ k)
  constructor
  · intro i
    rw [disjoint_iff_inf_le]
    intro x hx
    rw [AddSubgroup.mem_bot]
    funext k
    have hle : (⨆ j, ⨆ (_ : j ≠ i), AddSubgroup.pi Set.univ fun k => ℳ k j) ≤
        (⨆ j, ⨆ (_ : j ≠ i), ℳ k j).comap (Pi.evalAddMonoidHom G k) :=
      iSup₂_le fun j hj y hy =>
        le_iSup₂ (f := fun j (_ : j ≠ i) => ℳ k j) j hj (hy k (Set.mem_univ k))
    have h0 := ((h k).1 i).le_bot
      (show x k ∈ ℳ k i ⊓ ⨆ j, ⨆ (_ : j ≠ i), ℳ k j from
        ⟨hx.1 k (Set.mem_univ k), hle hx.2⟩)
    simpa using h0
  · rw [eq_top_iff]
    intro x _
    rw [← Finset.univ_sum_single x]
    refine sum_mem fun k _ => ?_
    have hk : x k ∈ ⨆ i, ℳ k i := (h k).2 ▸ AddSubgroup.mem_top (x k)
    have hle : (⨆ i, ℳ k i).map (AddMonoidHom.single G k) ≤
        ⨆ i, AddSubgroup.pi Set.univ fun k => ℳ k i := by
      rw [AddSubgroup.map_iSup]
      refine iSup_mono fun i => ?_
      rintro _ ⟨y, hy, rfl⟩ l _
      by_cases hl : l = k
      · subst hl
        rw [AddMonoidHom.single_apply, Pi.single_eq_same]
        exact hy
      · rw [AddMonoidHom.single_apply, Pi.single_eq_of_ne hl]
        exact (ℳ l i).zero_mem
    exact hle ⟨x k, hk, rfl⟩

end GradedModule
