/-
Words in which one strand passes outside of all others.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Family
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Slots
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.WordBlocks

/-!
# The outer strand

In the word with each generator once the first strand passes outside of all others.  For such a word
a property of the strands at the narrow slices that changes only at the outer strand of a letter
holds everywhere: the other strands carry it once round the circle.

## Main results

* `KnotContact.Thin.Blocks.IsClosed.forall_of_outer`: properties of all strands.
* `KnotContact.Thin.Blocks.outer_eq_slot_unknotWord`: the word with each generator once.
-/

namespace KnotContact.Thin.Blocks

open Braid

variable {n m M q K : ℕ} {β : Blocks n}

/-- A property that only the outer strand of a letter can change, where the strand `i₀` is the
outer one of all letters. -/
theorem IsClosed.forall_of_outer (hβ : β.IsClosed M) (hM : 0 < M) (hq : 0 < q) {i₀ : Fin n}
    (hout : ∀ j g, β.getD j none = some g → outer g = β.slot j i₀)
    {Z : ZMod (2 * (M * q)) → Fin n → Prop} (h0 : Z 0 i₀)
    (h1 : ∀ s i, (∀ g, β.letter q s = some g → i ≠ outer g) →
      (Z s i ↔ Z (s + 1) (β.renumber q s i)))
    (h2 : ∀ s g, β.letter q s = some g → Z s (inner g) →
      (Z s (outer g) ↔ Z (s + 1) (β.renumber q s (outer g)))) (s i) : Z s i := by
  have hm : 0 < M * q := Nat.mul_pos hM hq
  have : NeZero (2 * (M * q)) := ⟨by omega⟩
  -- the strands in their slots
  let W (k : ℕ) (i : Fin n) : Prop := Z k (β.slot (k / q) i)
  have hW0 (i) : W 0 i ↔ Z 0 i := by
    simp only [W, Nat.cast_zero, Nat.zero_div]
    rfl
  have hlet {k : ℕ} (hk : k < 2 * (M * q)) :
      β.letter q (k : ZMod (2 * (M * q))) = β.getD (k / q) none := by
    rw [letter, ZMod.val_natCast_of_lt hk]
  have hne {k : ℕ} (hk : k < 2 * (M * q)) {i : Fin n} (hi : i ≠ i₀) :
      W k i ↔ W (k + 1) i := by
    have h := h1 k (β.slot (k / q) i) fun g hg => by
      rw [hlet hk] at hg
      rw [hout _ _ hg]
      exact fun h => hi ((β.slot _).injective h)
    rwa [β.renumber_slot hk, ← Nat.cast_succ] at h
  have hall {k : ℕ} (hk : k ≤ 2 * (M * q)) {i : Fin n} (hi : i ≠ i₀) : W 0 i ↔ W k i := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (hne (by omega) hi)
  have hlast (i) : W (2 * (M * q)) i ↔ W 0 (β.slot M i) := by
    have h3 : 2 * (M * q) / q = 2 * M := by
      rw [← mul_assoc, Nat.mul_div_cancel _ hq]
    simp only [hW0, W, h3, ZMod.natCast_self]
    rw [β.slot_of_length_le (by rw [hβ.length_eq]; omega), hβ.length_eq]
  -- once round the circle
  have h3 (i) : W 0 i := by
    obtain ⟨t, ht⟩ := (hβ.sameCycle i i₀).exists_pow_eq'
    obtain ⟨-, ht⟩ := ht
    induction t generalizing i with
    | zero => exact (hW0 _).2 (by rwa [show i = i₀ from ht])
    | succ t ih =>
      by_cases hi : i = i₀
      · exact (hW0 _).2 (hi ▸ h0)
      · exact (hall le_rfl hi).2 ((hlast i).2 (ih _ (by rwa [pow_succ] at ht)))
  have h4 {k : ℕ} (hk : k ≤ 2 * (M * q)) (i) : W k i := by
    by_cases hi : i = i₀
    · subst hi
      induction k with
      | zero => exact h3 _
      | succ k ih =>
        have hk' : k < 2 * (M * q) := by omega
        have h5 := ih (by omega)
        have key : Z k (β.slot (k / q) i) ↔
            Z (k + 1) (β.renumber q (k : ZMod (2 * (M * q))) (β.slot (k / q) i)) := by
          rcases hg : β.letter q (k : ZMod (2 * (M * q))) with _ | g
          · exact h1 _ _ fun g hg' => by simp [hg] at hg'
          · have hg' := hout _ _ ((hlet hk').symm.trans hg)
            rw [← hg']
            refine h2 _ _ hg ?_
            obtain ⟨j, hj⟩ := (β.slot (k / q)).surjective (inner g)
            have hj' : j ≠ i := by
              rintro rfl
              exact outer_ne_inner g (hg'.trans hj)
            have h6 := (hall (by omega : k ≤ 2 * (M * q)) hj').1 (h3 j)
            simpa only [W, hj] using h6
        rw [β.renumber_slot hk', ← Nat.cast_succ] at key
        exact key.1 h5
    · exact (hall hk hi).1 (h3 i)
  have h5 := h4 (ZMod.val_lt s).le ((β.slot (s.val / q)).symm i)
  simpa only [W, ZMod.natCast_zmod_val, Equiv.apply_symm_apply] using h5

/-- In the word with each generator once the first strand passes outside of all others. -/
theorem outer_eq_slot_unknotWord (hn : 0 < n) {j : ℕ} {g : Fin (n - 1) × Bool}
    (h : (ofWord K M (unknotWord n)).getD j none = some g) :
    outer g = (ofWord K M (unknotWord n)).slot j ⟨0, hn⟩ := by
  have h1 {j : ℕ} (hj : K ≤ j) (hj' : j < K + (n - 1)) :
      (ofWord K M (unknotWord n)).getD j none = some (⟨j - K, by omega⟩, true) := by
    rw [ofWord, List.getD_append_right _ _ _ _ (by simpa using hj),
      List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp [unknotWord]
  have h2 (j : ℕ) (hj : j ≤ K + (n - 1)) :
      ((ofWord K M (unknotWord n)).slot j ⟨0, hn⟩).val = j - K := by
    induction j with
    | zero => simp [slot]
    | succ j ih =>
      rw [slot_succ]
      obtain h3 | h3 := lt_or_ge j K
      · rw [getD_ofWord (.inl h3), Option.elim_none, ih (by omega)]
        omega
      · rw [h1 h3 (by omega), Option.elim_some, adjSwap_val, ih (by omega)]
        simp
        omega
  have h3 : K ≤ j ∧ j < K + (n - 1) := by
    by_contra h3
    rw [getD_ofWord (by simp; omega)] at h
    simp at h
  rw [h1 h3.1 h3.2] at h
  obtain rfl := Option.some.inj h
  exact Fin.ext (h2 j h3.2.le).symm

end KnotContact.Thin.Blocks
