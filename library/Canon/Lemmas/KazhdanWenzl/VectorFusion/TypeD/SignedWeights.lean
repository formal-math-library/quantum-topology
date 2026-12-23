/-
The weights of type D as non-negative weights with a sign.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Labelling
import Canon.Lemmas.KazhdanWenzl.VectorFusion.TypeD.OrthogonalRows

/-!
# Weights of type D with the sign of the last coordinate

* `TubaWenzl.signedWeight`: the weight of type D of a non-negative weight and a sign.
* `TubaWenzl.isStep_signedWeight`: when two of them differ by a unit vector.
-/

namespace TubaWenzl

variable {n M : ℕ}

/-- The dominant weights of level `M` with non-negative coordinates. -/
def levelWeights (n M : ℕ) : Set (Fin n → ℕ) :=
  {w | Antitone w ∧ ∀ i j : Fin n, i.val = 0 → j.val = 1 → w i + w j ≤ M}

/-- There are finitely many of them. -/
theorem finite_levelWeights (hn : 2 ≤ n) : (levelWeights n M).Finite :=
  (Set.finite_Iic fun _ => M).subset fun w hw i => by
    have h0 := hw.1 (show ⟨0, by omega⟩ ≤ i from Nat.zero_le i.val)
    have h1 := hw.2 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl rfl
    show w i ≤ M
    omega

/-- A weight, with its last coordinate negated for the negative sign. -/
def signedWeight (l : Fin n) (w : Fin n → ℕ) (s : Bool) (i : Fin n) : ℤ :=
  if i = l ∧ s = true then -(w i : ℤ) else w i

variable {l : Fin n} {w w' : Fin n → ℕ} {s s' : Bool}

/-- Weights with signs are weights of type D. -/
theorem signedWeight_mem (hn : 3 ≤ n) (hl : l.val + 1 = n) (hw : w ∈ levelWeights n M) :
    signedWeight l w s ∈ weightsD n M := by
  refine ⟨fun i j hij => ?_, fun i j hi hj => ?_⟩
  · have h1 : i ≠ l := fun h => by
      subst h
      have := Fin.lt_def.1 hij
      omega
    have h2 := hw.1 hij.le
    have h3 : |signedWeight l w s j| = w j := by
      rw [signedWeight]
      split_ifs <;> simp
    rw [h3, signedWeight, if_neg fun h => h1 h.1]
    exact_mod_cast h2
  · have h1 : i ≠ l := fun h => by subst h; omega
    have h2 : j ≠ l := fun h => by subst h; omega
    rw [signedWeight, signedWeight, if_neg fun h => h1 h.1, if_neg fun h => h2 h.1]
    exact_mod_cast hw.2 i j hi hj

/-- Different weights with signs are different weights of type D. -/
theorem signedWeight_injective (hs : s = true → w l ≠ 0) (hs' : s' = true → w' l ≠ 0)
    (h : signedWeight l w s = signedWeight l w' s') : w = w' ∧ s = s' := by
  have h1 : ∀ i, w i = w' i := fun i => by
    have := congrFun h i
    simp only [signedWeight] at this
    split_ifs at this <;> omega
  refine ⟨funext h1, ?_⟩
  have h2 := congrFun h l
  have h3 := h1 l
  cases s <;> cases s' <;> simp [signedWeight] at * <;> omega

/-- Every weight of type D is a non-negative weight with a sign. -/
theorem exists_signedWeight_eq (hn : 3 ≤ n) (hl : l.val + 1 = n) {x : Fin n → ℤ}
    (hx : x ∈ weightsD n M) : ∃ w ∈ levelWeights n M, ∃ s : Bool, (s = true → w l ≠ 0) ∧
      signedWeight l w s = x := by
  have hpos : ∀ i, i ≠ l → 0 ≤ x i := fun i hi =>
    (abs_nonneg (x l)).trans (hx.1 i l (Fin.lt_def.2 (by have := Fin.val_ne_of_ne hi; omega)))
  refine ⟨fun i => (x i).natAbs, ⟨fun i j hij => ?_, fun i j hi hj => ?_⟩, decide (x l < 0),
    fun h => ?_, funext fun i => ?_⟩
  · rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · have h1 := hx.1 i j hij
      rw [Int.abs_eq_natAbs] at h1
      simp only
      omega
  · have h1 := hpos i fun h => by subst h; omega
    have h2 := hpos j fun h => by subst h; omega
    have h3 := hx.2 i j hi hj
    simp only
    omega
  · have := of_decide_eq_true h
    simp only
    omega
  · have h1 := hpos i
    simp only [signedWeight, decide_eq_true_eq]
    split_ifs with h
    · obtain ⟨rfl, h⟩ := h
      omega
    · by_cases hi : i = l
      · subst hi
        have : ¬ x i < 0 := fun h' => h ⟨rfl, h'⟩
        omega
      · have := h1 hi
        omega

/-- **Steps of the weights.**  Two weights with signs differ by a unit vector when the non-negative
weights do and, if their last coordinates are not zero, the signs agree. -/
theorem isStep_signedWeight (hs : s = true → w l ≠ 0) (hs' : s' = true → w' l ≠ 0) :
    IsStep (signedWeight l w s) (signedWeight l w' s') ↔
      IsStep w w' ∧ (w l ≠ 0 → w' l ≠ 0 → s = s') := by
  have hne : ∀ k, k ≠ l → signedWeight l w s k = w k ∧ signedWeight l w' s' k = w' k :=
    fun k hk => ⟨if_neg fun h => hk h.1, if_neg fun h => hk h.1⟩
  have hl : signedWeight l w s l = (if s = true then -(w l : ℤ) else w l) ∧
      signedWeight l w' s' l = (if s' = true then -(w' l : ℤ) else w' l) := by
    simp [signedWeight]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨⟨i, ?_, fun k hk => ?_⟩, fun h1 h2 => ?_⟩
    · by_cases hil : i = l
      · subst hil
        rw [hl.1, hl.2] at hi
        grind
      · rw [(hne i hil).1, (hne i hil).2] at hi
        omega
    · have hk := h k hk
      by_cases hkl : k = l
      · subst hkl
        rw [hl.1, hl.2] at hk
        grind
      · rw [(hne k hkl).1, (hne k hkl).2] at hk
        omega
    · by_cases hil : l = i
      · subst hil
        rw [hl.1, hl.2] at hi
        grind
      · have hk := h l hil
        rw [hl.1, hl.2] at hk
        grind
  · rintro ⟨⟨i, hi, h⟩, hc⟩
    refine ⟨i, ?_, fun k hk => ?_⟩
    · by_cases hil : i = l
      · subst hil
        rw [hl.1, hl.2]
        grind
      · rw [(hne i hil).1, (hne i hil).2]
        omega
    · have hk := h k hk
      by_cases hkl : k = l
      · subst hkl
        rw [hl.1, hl.2]
        grind
      · rw [(hne k hkl).1, (hne k hkl).2, hk]

end TubaWenzl
