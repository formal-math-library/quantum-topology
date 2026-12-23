/-
Moves of strands by one column.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.SuccPred
import Mathlib.Logic.Relation

/-!
# Moves of strands by one column

The strands of a row of bricks are at increasing integral positions.  Any positions of them are
reached from any other ones by moves of one strand by one column.

* `FoamCat.Sl2.IsHop`: such a move.
* `FoamCat.Sl2.reflTransGen_isHop`: all positions are reached.
-/

open Relation

namespace FoamCat.Sl2

/-- The positions `X` and `Y` of `n` strands are the same, or differ by a move of one strand by one
column.  The other members of the sequences are no strands: they change only where no strand
moves. -/
def IsHop (n : ℕ) (X Y : ℤ → ℤ) : Prop :=
  StrictMono X ∧ StrictMono Y ∧ ((∀ k : ℤ, 0 ≤ k → k < n → X k = Y k) ∨
    ∃ a : ℤ, 0 ≤ a ∧ a < n ∧ (∀ k ≠ a, X k = Y k) ∧ (Y a = X a + 1 ∨ Y a = X a - 1))

variable {n : ℕ} {X Y : ℤ → ℤ}

/-- Moves can be undone. -/
theorem IsHop.symm (h : IsHop n X Y) : IsHop n Y X :=
  ⟨h.2.1, h.1, h.2.2.imp (fun h k h₀ h₁ => (h k h₀ h₁).symm) fun ⟨a, h₀, h₁, h, h'⟩ =>
    ⟨a, h₀, h₁, fun k hk => (h k hk).symm, by omega⟩⟩

/-- Strands are moved to the right, the last one that has to move first. -/
theorem reflTransGen_isHop_of_le (hX : StrictMono X) (hY : StrictMono Y) (hle : ∀ k, X k ≤ Y k)
    (h : ∀ k : ℤ, k < 0 ∨ (n : ℤ) ≤ k → X k = Y k) : ReflTransGen (IsHop n) X Y := by
  induction hm : (∑ k ∈ Finset.Ico 0 (n : ℤ), (Y k - X k)).toNat generalizing X with
  | zero =>
    have h₀ := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.2 (hle k)).1
      (le_antisymm (Int.toNat_eq_zero.1 hm) (Finset.sum_nonneg fun k _ => sub_nonneg.2 (hle k)))
    obtain rfl : X = Y := funext fun k => by
      by_cases hk : k < 0 ∨ (n : ℤ) ≤ k
      · exact h k hk
      · have := h₀ k (by simp; omega)
        omega
    exact .refl
  | succ m ih =>
    obtain ⟨a, ha, ha'⟩ := Int.exists_greatest_of_bdd (P := fun k => X k < Y k)
      ⟨n, fun k hk => by
        by_contra! hn
        exact hk.ne (h k (.inr hn.le))⟩
      (by
        by_contra! hn
        rw [Finset.sum_eq_zero fun k _ => by have := hle k; have := hn k; omega] at hm
        exact absurd hm (by simp))
    have han : 0 ≤ a ∧ a < n := by
      by_contra hn
      exact ha.ne (h a (by omega))
    have hX' : StrictMono (Function.update X a (X a + 1)) := by
      refine strictMono_int_of_lt_succ fun k => ?_
      have h₁ := hX (lt_add_one k)
      rcases eq_or_ne k a with rfl | hk
      · rw [Function.update_self, Function.update_of_ne (by omega)]
        have h₂ := hY (lt_add_one k)
        have h₃ : ¬X (k + 1) < Y (k + 1) := fun h₃ => by have := ha' _ h₃; omega
        omega
      · rw [Function.update_of_ne hk, Function.update_apply]
        split_ifs with hk'
        · rw [hk'] at h₁
          omega
        · exact h₁
    refine .head ⟨hX, hX', .inr ⟨a, han.1, han.2, fun k hk => (Function.update_of_ne hk _ _).symm,
      .inl (Function.update_self ..)⟩⟩ (ih hX' (fun k => ?_) (fun k hk => ?_) ?_)
    · rw [Function.update_apply]
      split_ifs with hk
      · rw [hk]
        omega
      · exact hle k
    · rw [Function.update_of_ne (by omega), h k hk]
    · have e : ∀ k, Y k - Function.update X a (X a + 1) k = (Y k - X k) - if k = a then 1 else 0 :=
        fun k => by
          rw [Function.update_apply]
          split_ifs with hk
          · rw [hk]
            omega
          · omega
      rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, Finset.sum_ite_eq' _ a,
        if_pos (by simp [han])]
      omega

/-- All positions of the strands are reached by moves of one strand by one column. -/
theorem reflTransGen_isHop (hX : StrictMono X) (hY : StrictMono Y) :
    ReflTransGen (IsHop n) X Y := by
  let push (Z : ℤ → ℤ) (k : ℤ) : ℤ :=
    if k < 0 then min (X 0) (Y 0) + k else if k < n then Z k else max (X n) (Y n) + k
  have hpush : ∀ {Z : ℤ → ℤ}, StrictMono Z → min (X 0) (Y 0) ≤ Z 0 → Z n ≤ max (X n) (Y n) →
      StrictMono (push Z) := fun {Z} hZ h₀ h₁ => strictMono_int_of_lt_succ fun k => by
    have h₂ := hZ (lt_add_one k)
    have h₃ := hZ.monotone (show 0 ≤ (n : ℤ) by omega)
    have h₄ : k + 1 = 0 → Z (k + 1) = Z 0 := congrArg Z
    have h₅ : k + 1 = n → Z (k + 1) = Z n := congrArg Z
    simp only [push]
    split_ifs <;> omega
  have hstep : ∀ {Z : ℤ → ℤ}, StrictMono Z → StrictMono (push Z) → IsHop n Z (push Z) :=
    fun {Z} hZ hZ' => ⟨hZ, hZ', .inl fun k h₀ h₁ => by
      simp only [push]
      rw [if_neg (by omega), if_pos h₁]⟩
  have hX' := hpush hX (min_le_left _ _) (le_max_left _ _)
  have hY' := hpush hY (min_le_right _ _) (le_max_right _ _)
  have hZ : StrictMono fun k => max (push X k) (push Y k) := fun i j hij =>
    max_lt_max (hX' hij) (hY' hij)
  have hout : ∀ k : ℤ, k < 0 ∨ (n : ℤ) ≤ k → push X k = push Y k := fun k hk => by
    simp only [push]
    split_ifs <;> omega
  refine .head (hstep hX hX') (.trans (b := fun k => max (push X k) (push Y k)) ?_
    (.tail (b := push Y) ?_ (hstep hY hY').symm))
  · exact reflTransGen_isHop_of_le hX' hZ (fun k => le_max_left _ _) fun k hk => by
      rw [← hout k hk, max_self]
  · have h := reflTransGen_isHop_of_le (n := n) hY' hZ (fun k => le_max_right _ _) fun k hk => by
      rw [hout k hk, max_self]
    have : Std.Symm (IsHop n) := ⟨fun _ _ h => h.symm⟩
    exact ReflTransGen.stdSymm.symm _ _ h

end FoamCat.Sl2
