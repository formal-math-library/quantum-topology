/-
Passages and straight lines in the mirror.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.WordCurls

/-!
# Lines in the mirror

The reflection of the plane in a diagonal changes the signs of all passages and carries straight
lines to straight lines.

## Main results

* `Words.passes_reflect`: passages of the reflected lines.
* `Words.IsStraight.reflect`: reflected straight lines.
-/

namespace FurtherProofs.GraphManifold.Words

variable {a b : ℤ → ZMod 4} {σ : ℤ} {v : Fin 2 → ℤ}

/-- Turns in the mirror. -/
theorem turn_reflect (a b c : ZMod 4) : turn (3 - a) (3 - b) (3 - c) = -turn a b c := by
  revert a b c; decide

/-- A passage in the mirror. -/
theorem isPassage_reflect {n m : ℤ} {T : ℕ} :
    IsPassage σ (reflect a) (reflect b) n m T ↔ IsPassage (-σ) a b n m T := by
  have e : ∀ d : ZMod 4, 3 - d + 2 = 3 - (d + 2) := by decide
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨fun t ht => ?_, ?_, ?_⟩
  · exact sub_right_injective (h1 t ht)
  · rw [reflect, reflect, reflect, e, e, turn_reflect] at h2
    rw [← h2, neg_neg]
  · rw [reflect, reflect, reflect, e, turn_reflect] at h3
    rw [← h3, neg_neg]
  · rw [reflect, reflect, h1 t ht]
  · rw [reflect, reflect, reflect, e, e, turn_reflect, h2, neg_neg]
  · rw [reflect, reflect, reflect, e, turn_reflect, h3, neg_neg]

/-- **Passages in the mirror.** -/
theorem passes_reflect : Passes σ (reflect a) (reflect b) ↔ Passes (-σ) a b := by
  have e : backwards (reflect b) = reflect (backwards b) := by
    have key : ∀ d : ZMod 4, 3 - d + 2 = 3 - (d + 2) := by decide
    exact funext fun n => key _
  rw [Passes, Passes, e]
  simp only [isPassage_reflect]

/-- The reflected ray. -/
theorem exists_reflect_ray (hv : IsCoprime (v 0) (v 1)) :
    ∃ m, ∀ n, reflect (ray v) n = ray ![-v 1, -v 0] (n + m) := by
  have hN := period_pos (ne_zero_of_isCoprime hv)
  obtain ⟨m, s, h⟩ := exists_mul_eq hv 1
  refine ⟨m, fun n => ?_⟩
  have h1 := Int.emod_nonneg (|v 0| * n) hN.ne'
  have h2 := Int.emod_lt_of_pos (|v 0| * n) hN
  have h3 := Int.mul_ediv_add_emod (|v 0| * n) (|v 0| + |v 1|)
  have h4 := ((Int.ediv_emod_unique hN (a := |v 1| * (n + m))
    (r := |v 0| + |v 1| - 1 - |v 0| * n % (|v 0| + |v 1|))
    (q := n + m - |v 0| * n / (|v 0| + |v 1|) - s - 1)).2 ⟨by linarith, by omega, by omega⟩).2
  have h0 : v 0 = 0 → |v 0| = 0 := abs_eq_zero.2
  have h0' : v 1 = 0 → |v 1| = 0 := abs_eq_zero.2
  show 3 - ray v n = if |-v 1| * (n + m) % (|-v 1| + |-v 0|) < |-v 0| then
    if 0 < -v 0 then 3 else 1 else if 0 < -v 1 then 2 else 0
  rw [abs_neg, abs_neg, add_comm |v 1|, h4, ray]
  generalize |v 0| * n % (|v 0| + |v 1|) = r at *
  by_cases h5 : r < |v 1|
  · rw [if_pos h5, if_neg (by omega : ¬ |v 0| + |v 1| - 1 - r < |v 0|)]
    rcases lt_or_gt_of_ne (show v 1 ≠ 0 by omega) with h6 | h6
    · rw [if_neg h6.not_gt, if_pos (neg_pos.2 h6)]
      rfl
    · rw [if_pos h6, if_neg (neg_neg_of_pos h6).not_gt]
      rfl
  · rw [if_neg h5, if_pos (by omega : |v 0| + |v 1| - 1 - r < |v 0|)]
    rcases lt_or_gt_of_ne (show v 0 ≠ 0 by omega) with h6 | h6
    · rw [if_neg h6.not_gt, if_pos (neg_pos.2 h6)]
      rfl
    · rw [if_pos h6, if_neg (neg_neg_of_pos h6).not_gt]
      rfl

/-- A straight line in the mirror. -/
theorem IsStraight.reflect (h : IsStraight v a) : IsStraight ![-v 1, -v 0] (reflect a) := by
  obtain ⟨hv, m, hm⟩ := h
  obtain ⟨k, hk⟩ := exists_reflect_ray hv
  refine ⟨by simpa using hv.symm.neg_neg, m + k, fun n => ?_⟩
  rw [← add_assoc, ← hk, Words.reflect, Words.reflect, hm]

end FurtherProofs.GraphManifold.Words
