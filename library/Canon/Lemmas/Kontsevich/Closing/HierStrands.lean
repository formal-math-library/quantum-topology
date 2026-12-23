/-
The position of the strands of the hierarchical data towards each other.
-/
import Canon.Lemmas.Kontsevich.Closing.HierData

/-!
# The strands of the hierarchical data

The ascending strands of the upper half of the hierarchical data keep the order of their real
parts and stay in front of the real axis; where one has the real part of a descending strand it
is in front of it; no strand is farther than the distance one from the real axis.

* `Kontsevich.Closing.strictMono_re_upperStrand`: the order of the ascending strands.
* `Kontsevich.Closing.im_upperStrand_nonpos`, `Kontsevich.Closing.im_upperStrand_le`: in front.
* `Kontsevich.Closing.abs_im_upperStrand_le`: the bound.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Closing

open Plat Braid StrandChord.Plat StrandChord.SlicedPlat StrandChord.ClosedPlat

/-- The strands of a word stay as near to the real axis as the radii of its half turns. -/
theorem abs_im_wordStrand_le {n : ℕ} (x : Fin n → ℝ) {δ : Fin (n - 1) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hδ : ∀ q, 0 ≤ δ q ∧ δ q ≤ C) (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    |(wordStrand x δ w k t).im| ≤ C := by
  induction w generalizing k t with
  | nil => simpa [wordStrand_nil] using hC
  | cons a w ih =>
    rcases le_or_gt t 1 with ht | ht
    · rw [wordStrand_cons_of_le _ _ _ _ _ ht]
      exact (abs_letterMove_im_le x a (hδ _).1 k t).trans (hδ _).2
    · rw [wordStrand_cons_of_one_le _ _ _ _ _ ht.le]
      exact ih _ _

variable {m : ℕ} {r : Fin m → ℝ} {π : Equiv.Perm (Fin m)} {u : ℝ}

/-- Above the height `1/2` a strand is a strand of the word of the nesting from its top place. -/
theorem upperStrand_eq_wordStrand (u : ℝ) (j : Fin (2 * m)) {t : ℝ} (ht : 1 / 2 ≤ t) :
    upperStrand r π u j t = wordStrand (hierBase (2 * m) u) (hierRadius (2 * m) u)
      (nestWord (2 * m) m) j ((1 - (4 * t - 3)) * (nestWord (2 * m) m).length / 2) := by
  rw [upperStrand_of_half_le u j ht, wordPath]
  congr 1
  exact (nestTop m).apply_symm_apply j

/-- The marks of the word of the nesting: the ascending strands. -/
theorem marksRight_isUp :
    MarksRight (nestWord (2 * m) m) (fun c : Fin (2 * m) => c.val % 2 = 0) :=
  (marksRight_nestWord le_rfl).1

variable (hu : 0 < u) (hu2 : u < 1 / 2)

include hu hu2 in
/-- **The ascending strands keep the order of their pairs.** -/
theorem strictMono_re_upperStrand (hπ : StrictMono fun k => r (π.symm k)) (t : ℝ) :
    StrictMono fun k : Fin m => (upperStrand r π u (even k) t).re := by
  intro k l hkl
  rcases le_or_gt (1 / 2 : ℝ) t with ht | ht
  · simp only [upperStrand_eq_wordStrand u _ ht]
    refine wordStrand_re_lt_of_marks (isAdmissible_hier hu hu2) marksRight_isUp ?_ ?_ ?_ _
    · simp [val_even]
    · simp [val_even]
    · rw [Fin.lt_def, val_even, val_even]
      have := Fin.lt_def.1 hkl
      omega
  · simp only [upperStrand_of_le_half u _ ht.le, Complex.ofReal_re, adapterShift, isUp_even,
      if_true, slot_even]
    have h0 := Real.smoothTransition.nonneg (4 * t - 1)
    have h1 := Real.smoothTransition.le_one (4 * t - 1)
    have hb := strictMono_hierBase (n := 2 * m) hu (by linarith)
      (show (nestTop m).symm (even k) < (nestTop m).symm (even l) from
        Fin.lt_def.2 (by rw [nestTop_symm_even, nestTop_symm_even]; exact hkl))
    have hr := mul_lt_mul_of_pos_left (hπ hkl) (pow_pos hu m)
    set s := Real.smoothTransition (4 * t - 1)
    rcases h0.eq_or_lt with hs | hs
    · rw [← hs]
      linarith
    · nlinarith

include hu hu2 in
/-- **The ascending strands stay in front of the real axis.** -/
theorem im_upperStrand_nonpos (k : Fin m) (t : ℝ) : (upperStrand r π u (even k) t).im ≤ 0 := by
  rcases le_or_gt (1 / 2 : ℝ) t with ht | ht
  · rw [upperStrand_eq_wordStrand u _ ht]
    exact wordStrand_im_nonpos (isAdmissible_hier hu hu2) marksRight_isUp (by simp [val_even]) _
  · simp [upperStrand_of_le_half u _ ht.le]

include hu hu2 in
/-- An ascending strand is in front of a descending one with the same real part. -/
theorem im_upperStrand_le (k l : Fin m) (t : ℝ)
    (hre : (upperStrand r π u (even k) t).re = (upperStrand r π u (odd l) t).re) :
    (upperStrand r π u (even k) t).im ≤ (upperStrand r π u (odd l) t).im := by
  rcases le_or_gt (1 / 2 : ℝ) t with ht | ht
  · simp only [upperStrand_eq_wordStrand u _ ht] at hre ⊢
    exact wordStrand_im_le_of_marks (isAdmissible_hier hu hu2) marksRight_isUp
      (by simp [val_even]) (by simp [val_odd]) _ hre
  · simp [upperStrand_of_le_half u _ ht.le]

include hu hu2 in
/-- No strand is farther than one from the real axis. -/
theorem abs_im_upperStrand_le (j : Fin (2 * m)) (t : ℝ) :
    |(upperStrand r π u j t).im| ≤ 1 := by
  rcases le_or_gt (1 / 2 : ℝ) t with ht | ht
  · rw [upperStrand_eq_wordStrand u _ ht]
    exact abs_im_wordStrand_le _ zero_le_one
      (fun q => ⟨(hierRadius_pos hu q).le, pow_le_one₀ hu.le (by linarith)⟩) _ _ _
  · simp [upperStrand_of_le_half u _ ht.le]

end Closing

end Kontsevich

end
