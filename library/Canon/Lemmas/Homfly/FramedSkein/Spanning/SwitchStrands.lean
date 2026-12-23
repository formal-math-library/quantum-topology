/-
The strands of two words which differ in the sign of one letter.
-/
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Braid.StrandCrossing

/-!
# Changing the sign of a letter

The closed braids of the words `w₁ ++ (i, b) :: w₂`, `b` a Boolean, have the same radii; their
heights differ only during the letter, where the strands in the slots `i` and `i + 1` are at
opposite heights and the others at the height zero.

## Main results

* `Braid.switchWord w₁ w₂ i b`: the word.
* `Braid.strandPos_switchWord_fst`, `Braid.strandPos_switchWord_eq`,
  `Braid.strandPos_switchWord_letter`.
-/

noncomputable section

namespace Braid

open ClosedBraid

variable {n : ℕ} (w₁ w₂ : List (Fin (n - 1) × Bool)) (i : Fin (n - 1))

/-- The word with the letter `(i, b)` between `w₁` and `w₂`. -/
def switchWord (b : Bool) : List (Fin (n - 1) × Bool) :=
  w₁ ++ (i, b) :: w₂

/-- The permutation does not see the sign of the letter. -/
theorem strandPerm_switchWord (b : Bool) :
    strandPerm (switchWord w₁ w₂ i b) = strandPerm (switchWord w₁ w₂ i true) := by
  simp [switchWord, strandPerm_append]

/-- The length does not depend on the sign of the letter. -/
theorem length_switchWord (b : Bool) :
    (switchWord w₁ w₂ i b).length = w₁.length + 1 + w₂.length := by
  simp [switchWord]
  omega

/-- The first coordinates of the half turn of a letter do not see its sign. -/
theorem halfTurn_re_bool (b : Bool) (k : Fin n) (s : ℝ) :
    (halfTurn (i, b) k s).re = (halfTurn (i, true) k s).re := by
  by_cases h : k.val = i.val
  · rw [halfTurn_left_re_eq _ h, halfTurn_left_re_eq _ h]
  by_cases h' : k.val = i.val + 1
  · rw [halfTurn_right_re_eq _ h', halfTurn_right_re_eq _ h']
  rw [halfTurn_other _ h h', halfTurn_other _ h h']

/-- During the letter the strands follow its half turn from the slots after `w₁`. -/
theorem strand_switchWord_letter (b : Bool) (k : Fin n) {t : ℝ} (h₀ : (w₁.length : ℝ) ≤ t)
    (h₁ : t ≤ w₁.length + 1) :
    strand (switchWord w₁ w₂ i b) k t = halfTurn (i, b) (strandPerm w₁ k) (t - w₁.length) := by
  rw [switchWord, strand_append_of_ge _ _ _ h₀, strand_cons_of_le _ _ _ (by linarith)]

/-- After the letter the strands follow `w₂`. -/
theorem strand_switchWord_after (b : Bool) (k : Fin n) {t : ℝ} (h : (w₁.length : ℝ) + 1 ≤ t) :
    strand (switchWord w₁ w₂ i b) k t =
      strand w₂ (BraidGroup.adjSwap n i (strandPerm w₁ k)) (t - w₁.length - 1) := by
  rw [switchWord, strand_append_of_ge _ _ _ (by linarith),
    strand_cons_of_one_le _ _ _ (by linarith)]

/-- The first coordinates of the strands do not see the sign of the letter. -/
theorem strand_switchWord_re (b : Bool) (k : Fin n) (t : ℝ) :
    (strand (switchWord w₁ w₂ i b) k t).re = (strand (switchWord w₁ w₂ i true) k t).re := by
  rcases le_total t (w₁.length : ℝ) with h | h
  · simp only [switchWord, strand_append_of_le _ _ _ h]
  rcases le_total t ((w₁.length : ℝ) + 1) with h' | h'
  · rw [strand_switchWord_letter _ _ _ _ _ h h', strand_switchWord_letter _ _ _ _ _ h h',
      halfTurn_re_bool]
  · rw [strand_switchWord_after _ _ _ _ _ h', strand_switchWord_after _ _ _ _ _ h']

/-- Outside the letter the strands do not see its sign. -/
theorem strand_switchWord_eq (b : Bool) (k : Fin n) {t : ℝ}
    (h : t ≤ w₁.length ∨ (w₁.length : ℝ) + 1 ≤ t) :
    strand (switchWord w₁ w₂ i b) k t = strand (switchWord w₁ w₂ i true) k t := by
  rcases h with h | h
  · simp only [switchWord, strand_append_of_le _ _ _ h]
  · rw [strand_switchWord_after _ _ _ _ _ h, strand_switchWord_after _ _ _ _ _ h]

/-- The radii of the closed braid do not see the sign of the letter. -/
theorem strandPos_switchWord_fst (b : Bool) (k : Fin n) (θ : ℝ) :
    (strandPos (switchWord w₁ w₂ i b) k θ).1 = (strandPos (switchWord w₁ w₂ i true) k θ).1 := by
  simp only [strandPos, pagePos, strandPerm_switchWord w₁ w₂ i b, length_switchWord,
    strand_switchWord_re w₁ w₂ i b]

/-- The angle at which a letter takes `δ`. -/
def letterAngle : ℝ :=
  2 * Real.pi / (w₁.length + 1 + w₂.length : ℕ)

/-- A letter takes a positive angle. -/
theorem letterAngle_pos : 0 < letterAngle w₁ w₂ :=
  div_pos Real.two_pi_pos (Nat.cast_pos.2 (by omega))

/-- The letters fill one turn. -/
theorem letterAngle_mul :
    letterAngle w₁ w₂ * ((w₁.length : ℝ) + 1 + w₂.length) = 2 * Real.pi := by
  rw [letterAngle]
  push_cast
  field_simp

/-- Over the first turn the closed braid follows the strands. -/
theorem strandPos_switchWord_of_mem (b : Bool) (k : Fin n) {θ : ℝ}
    (h₀ : 0 ≤ θ) (h₁ : θ ≤ 2 * Real.pi) :
    strandPos (switchWord w₁ w₂ i b) k θ =
      pagePos n (strand (switchWord w₁ w₂ i b) k (θ / letterAngle w₁ w₂)) := by
  rw [strandPos_of_mem_Icc _ k h₀ h₁, length_switchWord, letterAngle]
  congr 2
  field_simp

/-- Outside the letter the closed braid does not see its sign. -/
theorem strandPos_switchWord_eq (b : Bool) (k : Fin n) {θ : ℝ} (h₀ : 0 ≤ θ)
    (h₁ : θ ≤ 2 * Real.pi)
    (h : θ ∉ Set.Ioo (letterAngle w₁ w₂ * w₁.length) (letterAngle w₁ w₂ * (w₁.length + 1))) :
    strandPos (switchWord w₁ w₂ i b) k θ = strandPos (switchWord w₁ w₂ i true) k θ := by
  have hδ := letterAngle_pos w₁ w₂
  rw [strandPos_switchWord_of_mem _ _ _ _ _ h₀ h₁, strandPos_switchWord_of_mem _ _ _ _ _ h₀ h₁,
    strand_switchWord_eq _ _ _ _ _ ?_]
  rw [div_le_iff₀ hδ, le_div_iff₀ hδ]
  simp only [Set.mem_Ioo, not_and, not_lt] at h
  rcases le_or_gt θ (letterAngle w₁ w₂ * w₁.length) with e | e
  · left; linarith
  · right; linarith [h e]

/-- During the letter the closed braid follows its half turn. -/
theorem strandPos_switchWord_letter (b : Bool) (k : Fin n) {θ : ℝ}
    (h : θ ∈ Set.Icc (letterAngle w₁ w₂ * w₁.length) (letterAngle w₁ w₂ * (w₁.length + 1))) :
    strandPos (switchWord w₁ w₂ i b) k θ =
      pagePos n (halfTurn (i, b) (strandPerm w₁ k) (θ / letterAngle w₁ w₂ - w₁.length)) := by
  have hδ := letterAngle_pos w₁ w₂
  have hm := letterAngle_mul w₁ w₂
  have h0 : 0 ≤ letterAngle w₁ w₂ * w₁.length := by positivity
  have h2 : 0 ≤ letterAngle w₁ w₂ * w₂.length := by positivity
  rw [strandPos_switchWord_of_mem _ _ _ _ _ (h0.trans h.1) (by linarith [h.2]),
    strand_switchWord_letter _ _ _ _ _ (by rw [le_div_iff₀ hδ]; linarith [h.1])
      (by rw [div_le_iff₀ hδ]; linarith [h.2])]

end Braid
