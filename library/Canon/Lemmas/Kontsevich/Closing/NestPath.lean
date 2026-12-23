/-
The strands of the word of the nesting: the ascending strands stay in order and in front.
-/
import Canon.Lemmas.Kontsevich.Plat.WordPath
import Canon.Lemmas.StrandChord.SlicedPlat.Word
import Canon.Lemmas.StrandChord.ClosedPlat.SlideBraid

/-!
# The path of the nesting

The braid of the nesting has a word of positive letters none of which has an ascending strand on
its left.  Along the path of such a word the ascending strands keep the order of their real
parts and their imaginary parts are not positive, and where an ascending and a descending strand
have the same real part the descending one has the larger imaginary part.  So the descending
strands can be moved away in the imaginary direction.

* `Kontsevich.Closing.MarksRight`: no letter has a marked strand on its left.
* `Kontsevich.Closing.nestWord`, `Kontsevich.Closing.marksRight_nestWord`: the word.
* `Kontsevich.Closing.wordStrand_re_lt_of_marks`, `Kontsevich.Closing.wordStrand_im_nonpos`,
  `Kontsevich.Closing.wordStrand_im_le_of_marks`: the strands.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Closing

open Plat Braid StrandChord.SlicedPlat

variable {n : ℕ}

/-- The marks of the places after the letters of a word, read from the top. -/
def moveMarks : List (Fin (n - 1) × Bool) → (Fin n → Prop) → Fin n → Prop
  | [], S => S
  | a :: w, S => moveMarks w fun c => S (BraidGroup.adjSwap n a.1 c)

/-- Every letter is positive and the place on its left is not marked. -/
def MarksRight : List (Fin (n - 1) × Bool) → (Fin n → Prop) → Prop
  | [], _ => True
  | a :: w, S => a.2 = true ∧ ¬ S ⟨a.1.val, by omega⟩ ∧
      MarksRight w fun c => S (BraidGroup.adjSwap n a.1 c)

/-- The marks after two words. -/
theorem moveMarks_append (u v : List (Fin (n - 1) × Bool)) (S : Fin n → Prop) :
    moveMarks (u ++ v) S = moveMarks v (moveMarks u S) := by
  induction u generalizing S with
  | nil => rfl
  | cons a u ih => exact ih _

/-- The condition on two words. -/
theorem marksRight_append {u v : List (Fin (n - 1) × Bool)} {S : Fin n → Prop} :
    MarksRight (u ++ v) S ↔ MarksRight u S ∧ MarksRight v (moveMarks u S) := by
  induction u generalizing S with
  | nil => simp [MarksRight, moveMarks]
  | cons a u ih => simp [MarksRight, moveMarks, ih, and_assoc]

/-- A slide of a pair whose left member is the only mark on its way. -/
theorem marksRight_slideWord {i k : ℕ} (hk : i + k + 1 < n) {S : Fin n → Prop}
    (hS : ∀ c : Fin n, i ≤ c.val → c.val ≤ i + k + 1 → (S c ↔ c.val = i + k)) :
    MarksRight (slideWord n i k) S ∧ ∀ c, moveMarks (slideWord n i k) S c ↔
      if i ≤ c.val ∧ c.val ≤ i + k + 1 then c.val = i else S c := by
  induction k generalizing i with
  | zero =>
    refine ⟨trivial, fun c => ?_⟩
    show S c ↔ _
    split_ifs with hc
    · exact hS c hc.1 hc.2
    · rfl
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (i := i + 1) (by omega)
      (fun c hc hc' => (hS c (by omega) (by omega)).trans (by omega))
    have hi : i < n - 1 := by omega
    have hi' : i + 1 < n - 1 := by omega
    simp only [slideWord, marksRight_append, moveMarks_append]
    rw [letterWord, dif_pos hi, letterWord, dif_pos hi']
    set T := moveMarks (slideWord n (i + 1) k) S with hT
    have hsw : ∀ (q : Fin (n - 1)) (c : Fin n), (BraidGroup.adjSwap n q c).val =
        if c.val = q.val then q.val + 1 else if c.val = q.val + 1 then q.val else c.val := by
      intro q c
      split_ifs with hq hq'
      · exact adjSwap_val_left q hq
      · exact adjSwap_val_right q hq'
      · exact adjSwap_val_other q hq hq'
    have hT' : ∀ c : Fin n, T c ↔ (if i + 1 ≤ c.val ∧ c.val ≤ i + k + 2 then c.val = i + 1
        else S c) := fun c => (h2 c).trans (by
      split_ifs with ha hb hb <;> first | rfl | omega)
    have hT1 : ∀ c : Fin n, T (BraidGroup.adjSwap n ⟨i, hi⟩ c) ↔
        if i ≤ c.val ∧ c.val ≤ i + k + 2 then c.val = i else S c := by
      intro c
      have hv := hsw ⟨i, hi⟩ c
      simp only at hv
      rw [hT']
      by_cases hc : i ≤ c.val ∧ c.val ≤ i + k + 2
      · rw [if_pos hc]
        rcases eq_or_ne c.val i with h0 | h0
        · rw [if_pos h0] at hv
          rw [if_pos (by omega)]
          omega
        · rw [if_neg h0] at hv
          rcases eq_or_ne c.val (i + 1) with h3 | h3
          · rw [if_pos h3] at hv
            rw [if_neg (by omega), hS _ (by omega) (by omega)]
            omega
          · rw [if_neg h3] at hv
            rw [if_pos (by omega)]
            omega
      · rw [if_neg hc, if_neg (show c.val ≠ i by omega), if_neg (show c.val ≠ i + 1 by omega)]
          at *
        rw [Fin.ext hv, if_neg (by omega)]
    refine ⟨⟨⟨h1, rfl, ?_, trivial⟩, rfl, ?_, trivial⟩, fun c => ?_⟩
    · rw [hT', if_neg (by simp), hS _ le_rfl (by simp; omega)]
      simp
    · show ¬ T (BraidGroup.adjSwap n ⟨i, hi⟩ ⟨i + 1, by omega⟩)
      rw [hT1, if_pos (by simp; omega)]
      simp
    · show T (BraidGroup.adjSwap n ⟨i, hi⟩ (BraidGroup.adjSwap n ⟨i + 1, hi'⟩ c)) ↔ _
      have hv := hsw ⟨i + 1, hi'⟩ c
      simp only at hv
      rw [hT1]
      by_cases hc : i ≤ c.val ∧ c.val ≤ i + (k + 1) + 1
      · rw [if_pos hc, if_pos (by split_ifs at hv <;> omega)]
        split_ifs at hv <;> omega
      · rw [if_neg (show c.val ≠ i + 1 by omega), if_neg (show c.val ≠ i + 1 + 1 by omega)] at hv
        rw [if_neg hc, if_neg (by omega), Fin.ext hv]

variable (n) in
/-- The word of the nesting of the first `p` pairs. -/
def nestWord : ℕ → List (Fin (n - 1) × Bool)
  | 0 => []
  | p + 1 => nestWord p ++ slideWord n p p

/-- The word of the nesting represents its braid. -/
theorem mk_nestWord (p : ℕ) :
    BraidGroup.mk n (FreeGroup.mk (nestWord n p)) = nestBraid n p := by
  induction p with
  | zero => exact mk_nil
  | succ p ih => rw [nestWord, mk_append, ih, mk_slideWord]; rfl

/-- In the word of the nesting no letter has an ascending strand on its left. -/
theorem marksRight_nestWord {p : ℕ} (hp : 2 * p ≤ n) :
    MarksRight (nestWord n p) (fun c : Fin n => c.val % 2 = 0) ∧
      ∀ c, moveMarks (nestWord n p) (fun c : Fin n => c.val % 2 = 0) c ↔
        c.val < p ∨ (2 * p ≤ c.val ∧ c.val % 2 = 0) := by
  induction p with
  | zero => exact ⟨trivial, fun c => by simp [nestWord, moveMarks]⟩
  | succ p ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := marksRight_slideWord (i := p) (k := p) (by omega)
      (S := moveMarks (nestWord n p) fun c : Fin n => c.val % 2 = 0)
      (fun c hc hc' => (h2 c).trans (by omega))
    refine ⟨marksRight_append.2 ⟨h1, h3⟩, fun c => ?_⟩
    rw [nestWord, moveMarks_append, h4 c]
    split_ifs with hc
    · omega
    · rw [h2 c]
      omega

variable {x : Fin n → ℝ} {δ : Fin (n - 1) → ℝ}

/-- The imaginary part of a point of a positive letter has the sign of its side. -/
theorem letterMove_im_sign (hδ : ∀ q, 0 ≤ δ q) (q : Fin (n - 1)) (k : Fin n) (s : ℝ) :
    (k.val ≠ q.val → (letterMove x δ (q, true) k s).im ≤ 0) ∧
      (k.val ≠ q.val + 1 → 0 ≤ (letterMove x δ (q, true) k s).im) := by
  have hS0 := Real.smoothTransition.nonneg (3 * s - 1)
  have hS1 := Real.smoothTransition.le_one (3 * s - 1)
  have him : 0 ≤ -Real.sin (turnAngle true (3 * s - 1)) := by
    rw [neg_nonneg]
    refine Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_ <;>
      simp only [turnAngle, cond_true] <;> nlinarith [Real.pi_pos]
  have hp := mul_nonneg (hδ q) him
  by_cases h1 : k.val = q.val
  · rw [letterMove_left x δ (q, true) h1]
    simp [h1]
    linarith
  by_cases h2 : k.val = q.val + 1
  · rw [letterMove_right x δ (q, true) h2]
    simp [h2]
    linarith
  · simp [letterMove_other x δ (q, true) h1 h2]

/-- **The marked strands keep their order.** -/
theorem wordStrand_re_lt_of_marks (hx : IsAdmissible x δ) {w : List (Fin (n - 1) × Bool)}
    {S : Fin n → Prop} (hw : MarksRight w S) {i j : Fin n} (hi : S i) (hj : S j) (hij : i < j)
    (t : ℝ) : (wordStrand x δ w i t).re < (wordStrand x δ w j t).re := by
  induction w generalizing S i j t with
  | nil => simpa [wordStrand_nil] using hx.strictMono hij
  | cons a w ih =>
    obtain ⟨q, b⟩ := a
    obtain ⟨-, hq, hw'⟩ := hw
    have hiq : i.val ≠ q.val := fun h => hq (by
      have : i = ⟨q.val, by omega⟩ := Fin.ext h
      rwa [this] at hi)
    have hjq : j.val ≠ q.val := fun h => hq (by
      have : j = ⟨q.val, by omega⟩ := Fin.ext h
      rwa [this] at hj)
    have hlt := Fin.lt_def.1 hij
    rcases le_or_gt t 1 with ht | ht
    · rw [wordStrand_cons_of_le _ _ _ _ _ ht, wordStrand_cons_of_le _ _ _ _ _ ht]
      by_cases hi1 : i.val = q.val + 1
      · have hm := (hx.letterMove_re_mem (q, b) (Or.inr hi1) t).2
        rw [letterMove_other x δ (q, b) hjq (show j.val ≠ q.val + 1 by omega), Complex.ofReal_re]
        exact hm.trans_lt (hx.strictMono (Fin.lt_def.2 (show q.val + 1 < j.val by omega)))
      · rw [letterMove_other x δ (q, b) hiq hi1, Complex.ofReal_re]
        by_cases hj1 : j.val = q.val + 1
        · refine lt_of_lt_of_le ?_ (hx.letterMove_re_mem (q, b) (Or.inr hj1) t).1
          exact hx.strictMono (Fin.lt_def.2 (show i.val < q.val by omega))
        · rw [letterMove_other x δ (q, b) hjq hj1, Complex.ofReal_re]
          exact hx.strictMono hij
    · rw [wordStrand_cons_of_one_le _ _ _ _ _ ht.le, wordStrand_cons_of_one_le _ _ _ _ _ ht.le]
      have hinv : ∀ c, BraidGroup.adjSwap n q (BraidGroup.adjSwap n q c) = c :=
        Equiv.swap_apply_self _ _
      refine ih hw' (by simpa [hinv] using hi) (by simpa [hinv] using hj) (Fin.lt_def.2 ?_) _
      by_cases hi1 : i.val = q.val + 1
      · rw [adjSwap_val_right q hi1, adjSwap_val_other q hjq (by omega)]
        omega
      · rw [adjSwap_val_other q hiq hi1]
        by_cases hj1 : j.val = q.val + 1
        · rw [adjSwap_val_right q hj1]
          omega
        · rw [adjSwap_val_other q hjq hj1]
          exact hlt

/-- **The marked strands stay in front.** -/
theorem wordStrand_im_nonpos (hx : IsAdmissible x δ) {w : List (Fin (n - 1) × Bool)}
    {S : Fin n → Prop} (hw : MarksRight w S) {i : Fin n} (hi : S i) (t : ℝ) :
    (wordStrand x δ w i t).im ≤ 0 := by
  induction w generalizing S i t with
  | nil => simp [wordStrand_nil]
  | cons a w ih =>
    obtain ⟨q, b⟩ := a
    obtain ⟨rfl, hq, hw'⟩ := hw
    rcases le_or_gt t 1 with ht | ht
    · rw [wordStrand_cons_of_le _ _ _ _ _ ht]
      refine (letterMove_im_sign (fun q => (hx.pos q).le) q i t).1 fun h => hq ?_
      have : i = ⟨q.val, by omega⟩ := Fin.ext h
      rwa [this] at hi
    · rw [wordStrand_cons_of_one_le _ _ _ _ _ ht.le]
      exact ih hw' (by simpa [BraidGroup.adjSwap, Equiv.swap_apply_self] using hi) _

/-- A marked strand is in front of an unmarked one at the same real part. -/
theorem wordStrand_im_le_of_marks (hx : IsAdmissible x δ) {w : List (Fin (n - 1) × Bool)}
    {S : Fin n → Prop} (hw : MarksRight w S) {i j : Fin n} (hi : S i) (hj : ¬ S j) (t : ℝ)
    (hre : (wordStrand x δ w i t).re = (wordStrand x δ w j t).re) :
    (wordStrand x δ w i t).im ≤ (wordStrand x δ w j t).im := by
  induction w generalizing S i j t with
  | nil => simp [wordStrand_nil]
  | cons a w ih =>
    obtain ⟨q, b⟩ := a
    obtain ⟨rfl, hq, hw'⟩ := hw
    have hiq : i.val ≠ q.val := fun h => hq (by
      have : i = ⟨q.val, by omega⟩ := Fin.ext h
      rwa [this] at hi)
    rcases le_or_gt t 1 with ht | ht
    · rw [wordStrand_cons_of_le _ _ _ _ _ ht, wordStrand_cons_of_le _ _ _ _ _ ht] at hre ⊢
      have h1 := (letterMove_im_sign (x := x) (fun q => (hx.pos q).le) q i t).1 hiq
      by_cases hj1 : j.val = q.val + 1
      · exfalso
        have hne : i.val ≠ q.val + 1 := fun h => hj (by rwa [← Fin.ext (h.trans hj1.symm)])
        rw [letterMove_other x δ _ hiq hne, Complex.ofReal_re] at hre
        have hm := hx.letterMove_re_mem (q, true) (Or.inr hj1) t
        rw [← hre] at hm
        rcases lt_or_gt_of_ne hiq with h | h
        · exact (hx.strictMono (a := i) (b := ⟨q.val, by omega⟩) h).not_ge hm.1
        · exact (hx.strictMono (a := ⟨q.val + 1, by omega⟩) (b := i) (by
            rw [Fin.lt_def]; simp; omega)).not_ge hm.2
      · exact h1.trans ((letterMove_im_sign (fun q => (hx.pos q).le) q j t).2 hj1)
    · rw [wordStrand_cons_of_one_le _ _ _ _ _ ht.le, wordStrand_cons_of_one_le _ _ _ _ _ ht.le]
        at hre ⊢
      exact ih hw' (by simpa [BraidGroup.adjSwap, Equiv.swap_apply_self] using hi)
        (by simpa [BraidGroup.adjSwap, Equiv.swap_apply_self] using hj) _ hre

end Closing

end Kontsevich

end
