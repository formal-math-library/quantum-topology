/-
The signs over four-orbifolds which are joined at some of their ends, in the usual order.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FormDegree

/-!
# The signs of unions in the usual order

Two four-orbifolds are joined at some of their ends.  Let the joined ends be the last ones of both
halves, and let the other ends of the first half come before those of the second one.  Then the sign
over the union is explicit.  If all other ends of the first half are incoming, and all other ends of
the second half are outgoing, then it is the product of the parities of the operators over the
halves.

## Main results

* `FurtherProofs.Orbifold.LongNeck.isFormDegree_order`: **the sign in the usual order.**
* `FurtherProofs.Orbifold.LongNeck.isFormDegree_serial`: the sign over a serial union.
-/

open Function
open FurtherProofs.InstantonKnot (laterSum laterSum_eq_sum laterSum_inl laterSum_inr)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {η κ κ' : Type*} [Fintype η] [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
  {r₁ : η ⊕ κ → ℕ} {r₂ : η ⊕ κ' → ℕ} {r : κ ⊕ κ' → ℕ}
  (hη : ∀ j k, r₁ (.inl j) < r₁ (.inl k) ↔ r₂ (.inl j) < r₂ (.inl k))
  (h₁ : ∀ j k, r (.inl j) < r (.inl k) ↔ r₁ (.inr j) < r₁ (.inr k))
  (h₂ : ∀ j k, r (.inr j) < r (.inr k) ↔ r₂ (.inr j) < r₂ (.inr k))

private theorem sum_update_add {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ → ZMod 2) (k : κ)
    (u : ZMod 2) : ∑ j, update a k (a k + u) j = ∑ j, a j + u := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ k), ← Finset.add_sum_erase _ a (Finset.mem_univ k),
    Finset.sdiff_singleton_eq_erase]
  ring

include hη h₁ h₂

/-- **The sign in the usual order.** -/
theorem isFormDegree_order {ε : κ → ℝ} {ε' : κ' → ℝ} (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (hε' : ∀ k, ε' k = 1 ∨ ε' k = -1) (hr : ∀ j k, ε j = ε' k → r (.inl j) < r (.inr k))
    (hl₁ : ∀ k, ε k = 1 → ∀ j, r₁ (.inr k) < r₁ (.inl j))
    (hl₂ : ∀ k, ε' k = -1 → ∀ j, r₂ (.inr k) < r₂ (.inl j)) :
    IsFormDegree ε ε' r₁ r₂ r fun a b D =>
      D + D * ∑ k, b k + (∑ k, a k) * (∑ k, (if ε' k = 1 then b k else 0) + D) := by
  have hn : (-1 : ℝ) ≠ 1 := by norm_num
  have h0 : (1 : ZMod 2) + 1 = 0 := rfl
  have hη' (ε ε' : ℝ) (v : η → ZMod 2) (k : η) : laterSum (fun _ => ε) (r₁ ∘ .inl) v k =
      laterSum (fun _ => ε') (r₂ ∘ .inl) v k := by
    simp only [laterSum_eq_sum, comp_apply, hη, true_and]
  have h₁' (a : κ → ZMod 2) (k : κ) : laterSum ε (r ∘ .inl) a k = laterSum ε (r₁ ∘ .inr) a k := by
    simp only [laterSum_eq_sum, comp_apply, h₁]
  have h₂' (b : κ' → ZMod 2) (k : κ') : laterSum ε' (r ∘ .inr) b k =
      laterSum ε' (r₂ ∘ .inr) b k := by
    simp only [laterSum_eq_sum, comp_apply, h₂]
  refine ⟨by simp, fun v a b u k => ?_, fun v a b u k => ?_, fun v a b u k => ?_⟩
  · have h3 : ∑ j, (if ε j = 1 ∧ r₁ (.inl k) < r₁ (.inr j) then a j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg fun h => (h.2.trans (hl₁ j h.1 k)).false
    have h4 : ∑ j, (if ε' j = -1 ∧ r₂ (.inl k) < r₂ (.inr j) then b j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg fun h => (h.2.trans (hl₂ j h.1 k)).false
    rw [laterSum_inl, laterSum_inl, h3, h4, hη' 1 (-1)]
    linear_combination (∑ j, v j + (∑ j, v j) * ∑ j, b j + (∑ j, a j) *
      (∑ j, (if ε' j = 1 then b j else 0) + ∑ j, v j) -
        u * laterSum (fun _ => -1) (r₂ ∘ .inl) v k) * h0
  · have h3 (j : κ') : (if ε' j = ε k ∧ r (.inl k) < r (.inr j) then b j else 0) =
        if ε' j = ε k then b j else 0 :=
      if_congr (and_iff_left_of_imp fun h => hr k j h.symm) rfl rfl
    have h4 : (∑ j, if ε' j = ε k then b j else 0) + (if ε k = 1 then 0 else ∑ j, b j) =
        ∑ j, if ε' j = 1 then b j else 0 := by
      rcases hε k with h | h
      · simp [h]
      · rw [h, if_neg hn, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases hε' j with h | h <;> simp [h, hn, hn.symm, CharTwo.add_self_eq_zero]
    have h5 : (∑ j, if 1 = ε k ∧ r₁ (.inr k) < r₁ (.inl j) then v j else 0) +
        (if ε k = 1 then 0 else ∑ j, v j) = ∑ j, v j := by
      rcases hε k with h | h
      · simp [h, hl₁ k h]
      · simp [h, hn, hn.symm]
    have h6 : (if ε k = 1 then 0 else ∑ j, v j + ∑ j, b j) =
        (if ε k = 1 then 0 else ∑ j, v j) + if ε k = 1 then 0 else ∑ j, b j := by
      split_ifs <;> simp
    rw [laterSum_inl, laterSum_inr, sum_update_add, Finset.sum_congr rfl fun j _ => h3 j, h₁', h6]
    linear_combination (∑ j, v j + (∑ j, v j) * ∑ j, b j + (∑ j, a j) *
      (∑ j, (if ε' j = 1 then b j else 0) + ∑ j, v j) - u * laterSum ε (r₁ ∘ .inr) a k) * h0 -
        u * (h4 + h5)
  · have h3 : ∑ j, (if ε j = ε' k ∧ r (.inr k) < r (.inl j) then a j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg fun h => (h.2.trans (hr j k h.1)).false
    have h4 : ∑ j, (if ε' j = 1 then update b k (b k + u) j else 0) =
        ∑ j, (if ε' j = 1 then b j else 0) + if ε' k = 1 then u else 0 := by
      rw [← sum_update_add _ k]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain rfl | hj := eq_or_ne j k
      · simp only [update_self]
        split_ifs <;> simp
      · simp [hj]
    have h5 : (∑ j, if -1 = ε' k ∧ r₂ (.inr k) < r₂ (.inl j) then v j else 0) +
        (if ε' k = 1 then ∑ j, v j + ∑ j, a j else 0) =
          ∑ j, v j + if ε' k = 1 then ∑ j, a j else 0 := by
      rcases hε' k with h | h
      · simp [h, hn]
      · simp [h, hn, hl₂ k h]
    have h6 : (∑ j, a j) * (if ε' k = 1 then u else 0) = u * if ε' k = 1 then ∑ j, a j else 0 := by
      split_ifs <;> ring
    rw [laterSum_inr, laterSum_inr, sum_update_add, h3, h4, h₂']
    linear_combination (∑ j, v j + (∑ j, v j) * ∑ j, b j + (∑ j, a j) *
      (∑ j, (if ε' j = 1 then b j else 0) + ∑ j, v j) - u * laterSum ε' (r₂ ∘ .inr) b k) * h0 -
        u * h5 + h6

/-- **The sign over a serial union** is the product of the parities over the halves. -/
theorem isFormDegree_serial : IsFormDegree (fun _ : κ => -1) (fun _ : κ' => 1) r₁ r₂ r fun a b D =>
      (D + ∑ k, a k) * (D + ∑ k, b k) := by
  have hn : (-1 : ℝ) ≠ 1 := by norm_num
  convert isFormDegree_order hη h₁ h₂ (ε := fun _ => -1) (ε' := fun _ => 1) (by simp) (by simp)
    (fun _ _ h => (hn h).elim) (fun _ h => (hn h).elim) (fun _ h => (hn h.symm).elim) using 4
      with a b D
  have hD : D * D = D := by revert D; decide
  simp only [if_true]
  linear_combination hD

end FurtherProofs.Orbifold.LongNeck
