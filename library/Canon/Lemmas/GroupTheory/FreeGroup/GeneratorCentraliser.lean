/-
The centraliser of a generator of a free group.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.CommuteGenerator

/-!
# The centraliser of a generator of a free group

A reduced word that commutes with a generator begins with the generator or its inverse, so it is a
power of it by induction.

## Main results

* `FreeGroup.exists_zpow_eq_of_commute_of`: the centraliser of a generator is cyclic.
-/

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

/-- **The centraliser of a generator of a free group is cyclic**: an element that commutes with
the generator `x` is a power of `x`. -/
theorem exists_zpow_eq_of_commute_of {x : α} {w : FreeGroup α} (h : Commute w (of x)) :
    ∃ j : ℤ, w = of x ^ j := by
  induction hn : w.toWord.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases hL : w.toWord with _ | ⟨c, tl⟩
    · exact ⟨0, by rw [zpow_zero]; exact toWord_eq_nil_iff.1 hL⟩
    · have hc : c.1 = x := fst_eq_of_mem_head?_toWord_of_commute_of h (by rw [hL]; simp)
      have hw : w = mk [c] * mk tl := by
        rw [mul_mk, List.singleton_append, ← hL, mk_toWord]
      have hcx : Commute (mk [c]) (of x) := by
        obtain ⟨a, b⟩ := c
        obtain rfl : a = x := hc
        cases b
        · exact (Commute.refl (of a)).inv_left
        · exact Commute.refl (of a)
      have htl : Commute (mk tl) (of x) := by
        have e : mk tl = (mk [c])⁻¹ * w := by rw [hw, inv_mul_cancel_left]
        rw [e]
        exact hcx.inv_left.mul_left h
      have hred : IsReduced tl := by
        have h1 : IsReduced (c :: tl) := hL ▸ isReduced_toWord
        exact h1.tail
      have hlen : (mk tl).toWord.length < n := by
        rw [toWord_mk, hred.reduce_eq, ← hn, hL]
        simp
      obtain ⟨j, hj⟩ := ih _ hlen htl rfl
      obtain ⟨a, b⟩ := c
      obtain rfl : a = x := hc
      cases b
      · refine ⟨j - 1, ?_⟩
        rw [hw, hj, zpow_sub, zpow_one]
        exact ((Commute.refl (of a)).inv_left.zpow_right j).eq
      · refine ⟨j + 1, ?_⟩
        rw [hw, hj, zpow_add, zpow_one]
        exact ((Commute.refl (of a)).zpow_right j).eq

end FreeGroup
