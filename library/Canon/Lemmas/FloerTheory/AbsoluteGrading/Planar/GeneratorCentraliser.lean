/-
The elements of a free group that commute with a generator.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.CommuteGenerator
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# The centraliser of a letter

Every letter of a reduced word that commutes with a generator `x` is `x` or its inverse: the
first one is, and what is left when it is taken off commutes with `x` too.  So the word lies in
the subgroup that `x` generates.

## Main results

* `FloerTheory.AbsoluteGrading.exists_eq_zpow_of_commute_of`: it is a power of the generator.
-/

namespace FloerTheory.AbsoluteGrading

open FreeGroup

variable {α : Type*} [DecidableEq α] {x : α} {w : FreeGroup α}

/-- An element of a free group that commutes with a generator is a power of it. -/
theorem exists_eq_zpow_of_commute_of (hw : Commute w (of x)) : ∃ j : ℤ, w = of x ^ j := by
  suffices ∀ L : List (α × Bool), IsReduced L → Commute (FreeGroup.mk L) (of x) →
      FreeGroup.mk L ∈ Subgroup.zpowers (of x) by
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1
      (this w.toWord isReduced_toWord (by rwa [mk_toWord]))
    exact ⟨j, (hj.trans mk_toWord).symm⟩
  intro L
  induction L with
  | nil => exact fun _ _ => one_mem _
  | cons a L ih =>
    intro hL hc
    have ha : a.1 = x :=
      fst_eq_of_mem_head?_toWord_of_commute_of hc (by simp [toWord_mk, hL.reduce_eq])
    have hmem : FreeGroup.mk [a] ∈ Subgroup.zpowers (of x) := by
      obtain ⟨y, b⟩ := a
      obtain rfl : y = x := ha
      cases b
      · exact inv_mem (Subgroup.mem_zpowers (of y))
      · exact Subgroup.mem_zpowers (of y)
    rw [show FreeGroup.mk (a :: L) = FreeGroup.mk [a] * FreeGroup.mk L from
      (mul_mk (L₁ := [a]) (L₂ := L)).symm] at hc ⊢
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hmem
    refine mul_mem hmem (ih hL.tail ?_)
    simpa [← hj] using ((Commute.refl (of x)).zpow_left (-j)).mul_left hc

end FloerTheory.AbsoluteGrading
