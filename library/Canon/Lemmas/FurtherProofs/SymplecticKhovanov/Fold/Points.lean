import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.PairMotions
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Calculus

/-!
# The points of a small arc

A small pair in a gap between the symmetric points, as seen from its middle.

## Main results

* `SeidelSmith.strictMono_arcPoints`: the points increase.
* `SeidelSmith.range_arcPoints`: they are the pair and the other points.
-/

open Set Function SymplecticKhovanov

namespace SeidelSmith

variable {n i : ℕ} {η : ℝ}

theorem symmetricPoints_sub_gap_le (k : Fin (2 * n)) (h : k.val < i) :
    symmetricPoints n k - gap n i ≤ -1 / 2 := by
  have h1 : (k.val : ℝ) + 1 ≤ i := by exact_mod_cast h
  unfold symmetricPoints gap
  split_ifs with h2 h3 h4 h3 h4 <;> first | (exfalso; omega) | skip
  · linarith
  · have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast h2
    linarith
  · have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast h2
    have : (n : ℝ) + 1 ≤ i := by exact_mod_cast (by omega : n + 1 ≤ i)
    linarith
  · linarith

theorem le_symmetricPoints_sub_gap (k : Fin (2 * n)) (h : i ≤ k.val) :
    1 / 2 ≤ symmetricPoints n k - gap n i := by
  have h1 : (i : ℝ) ≤ k.val := by exact_mod_cast h
  unfold symmetricPoints gap
  split_ifs with h2 h3 h4 h3 h4 <;> first | (exfalso; omega) | skip
  · linarith
  · linarith
  · have : (n : ℝ) ≤ k.val := by exact_mod_cast (by omega : n ≤ k.val)
    linarith
  · linarith

theorem arcPoints_of_lt {k : Fin (2 * (n + 1))} (hi : i ≤ 2 * n) (h : k.val < i) :
    arcPoints n i η k = symmetricPoints n ⟨k.val, by omega⟩ - gap n i := by
  simp only [arcPoints, symmetricPoints, if_pos h]
  split_ifs <;> rfl

theorem arcPoints_of_gt {k : Fin (2 * (n + 1))} (h : i + 1 < k.val) :
    arcPoints n i η k = symmetricPoints n ⟨k.val - 2, by omega⟩ - gap n i := by
  simp only [arcPoints, symmetricPoints, if_neg (show ¬k.val < i by omega),
    if_neg (show ¬k.val = i by omega), if_neg (show ¬k.val = i + 1 by omega)]
  split_ifs <;> rfl

/-- **The points of an arc increase.** -/
theorem strictMono_arcPoints (hi : i ≤ 2 * n) (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) :
    StrictMono (arcPoints n i η) := by
  obtain ⟨h0, h1⟩ := hη
  have hs := FurtherTheory.SymplecticKhovanov.strictMono_symmetricPoints n
  have e0 : ∀ k : Fin (2 * (n + 1)), k.val = i → arcPoints n i η k = -η := fun k h => by
    simp [arcPoints, h]
  have e1 : ∀ k : Fin (2 * (n + 1)), k.val = i + 1 → arcPoints n i η k = η := fun k h => by
    simp [arcPoints, h]
  intro k l hkl
  have hkl' : k.val < l.val := hkl
  rcases lt_trichotomy k.val i with hk | hk | hk
  · rw [arcPoints_of_lt hi hk]
    have h2 := symmetricPoints_sub_gap_le (n := n) ⟨k.val, by omega⟩ hk
    rcases lt_trichotomy l.val i with hl | hl | hl
    · rw [arcPoints_of_lt hi hl]
      exact sub_lt_sub_right (hs hkl') _
    · rw [e0 l hl]
      linarith
    · rcases (Nat.succ_le_of_lt hl).eq_or_lt with hl' | hl'
      · rw [e1 l hl'.symm]
        linarith
      · rw [arcPoints_of_gt hl']
        have h3 := le_symmetricPoints_sub_gap (n := n) (i := i) ⟨l.val - 2, by omega⟩
          (by simp only; omega)
        linarith
  · rw [e0 k hk]
    rcases (Nat.succ_le_of_lt (hk ▸ hkl')).eq_or_lt with hl' | hl'
    · rw [e1 l hl'.symm]
      linarith
    · rw [arcPoints_of_gt hl']
      have h3 := le_symmetricPoints_sub_gap (n := n) (i := i) ⟨l.val - 2, by omega⟩
        (by simp only; omega)
      linarith
  · rcases (Nat.succ_le_of_lt hk).eq_or_lt with hk' | hk'
    · rw [e1 k hk'.symm, arcPoints_of_gt (by omega)]
      have h3 := le_symmetricPoints_sub_gap (n := n) (i := i) ⟨l.val - 2, by omega⟩
        (by simp only; omega)
      linarith
    · rw [arcPoints_of_gt hk', arcPoints_of_gt (by omega)]
      exact sub_lt_sub_right (hs (by simp only [Fin.mk_lt_mk]; omega)) _

/-- The points of an arc are a pair and the other points, as seen from its middle. -/
theorem range_arcPoints (hi : i ≤ 2 * n) (η : ℝ) : range (arcPoints n i η) =
    range (insertPair (fun k => symmetricPoints n k - gap n i) (-η) η) := by
  rw [range_insertPair]
  refine Subset.antisymm ?_ (union_subset (pair_subset ?_ ?_) ?_)
  · rintro _ ⟨k, rfl⟩
    rcases lt_trichotomy k.val i with h | h | h
    · exact .inr ⟨_, (arcPoints_of_lt hi h).symm⟩
    · exact .inl (.inl (by simp [arcPoints, h]))
    · rcases (Nat.succ_le_of_lt h).eq_or_lt with h' | h'
      · exact .inl (.inr (by simp [arcPoints, ← h']))
      · exact .inr ⟨_, (arcPoints_of_gt h').symm⟩
  · exact ⟨⟨i, by omega⟩, by simp [arcPoints]⟩
  · exact ⟨⟨i + 1, by omega⟩, by simp [arcPoints]⟩
  · rintro _ ⟨k, rfl⟩
    rcases lt_or_ge k.val i with h | h
    · exact ⟨⟨k.val, by omega⟩, arcPoints_of_lt hi h⟩
    · exact ⟨⟨k.val + 2, by omega⟩, arcPoints_of_gt (by simp only; omega)⟩

end SeidelSmith
