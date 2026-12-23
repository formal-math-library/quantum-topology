/-
The strands of the closed braids of one cycle with the crossings in order.
-/
import Canon.Lemmas.Braid.StrandCrossing
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.WordLoop

/-!
# The closed braid of the word of all generators once

In the closed braid of `crossingWord (d + 1) i` the strand of the slot `0` passes all the others,
one after the other: under the first `i` of them and over the others.

## Main results

* `Homfly.TorusLoop.strandPerm_crossingWord`.
* `Homfly.TorusLoop.wordY_crossingWord_lt`, `Homfly.TorusLoop.wordY_crossingWord_zero`,
  `Homfly.TorusLoop.wordH_crossingWord`: the orders of the strands over one turn.
* `Homfly.TorusLoop.wordY_crossingWord_start`: the order near the beginning of a turn.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid FramedAnnulus

variable {d i : ℕ}

/-- The length of the word. -/
theorem length_crossingWord : (crossingWord (d + 1) i).length = d := by simp [crossingWord]

/-- The letters of the word. -/
theorem get_crossingWord (j : Fin (crossingWord (d + 1) i).length) :
    ((crossingWord (d + 1) i).get j).1.val = j.val ∧
      ((crossingWord (d + 1) i).get j).2 = decide (j.val < i) := by
  unfold crossingWord at j ⊢
  rw [List.get_ofFn]
  exact ⟨rfl, rfl⟩

/-- The slot of a strand above the letter `j`. -/
theorem slot_crossingWord {j : ℕ} (hj : j ≤ d) (c : Fin (d + 1)) :
    (strandPerm ((crossingWord (d + 1) i).take j) c).val =
      if c.val = 0 then j else if c.val ≤ j then c.val - 1 else c.val := by
  induction j with
  | zero =>
    simp only [List.take_zero, strandPerm_nil, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ j ih =>
    have hj' : j < (crossingWord (d + 1) i).length := by rw [length_crossingWord]; omega
    specialize ih (by omega)
    obtain ⟨e, -⟩ := get_crossingWord ⟨j, hj'⟩
    simp only at e
    rw [strandPerm_take_succ _ ⟨j, hj'⟩]
    set l := (crossingWord (d + 1) i).get ⟨j, hj'⟩
    set k := strandPerm ((crossingWord (d + 1) i).take j) c
    by_cases h1 : k.val = j
    · rw [adjSwap_val_left l.1 (h1.trans e.symm), e]
      split_ifs at ih ⊢ <;> omega
    by_cases h2 : k.val = j + 1
    · rw [adjSwap_val_right l.1 (h2.trans (by rw [e])), e]
      split_ifs at ih ⊢ <;> omega
    · rw [adjSwap_val_other l.1 (by omega) (by omega)]
      split_ifs at ih ⊢ <;> omega

/-- **The permutation of the word**: every slot goes to the one before. -/
theorem strandPerm_crossingWord (c : Fin (d + 1)) :
    (strandPerm (crossingWord (d + 1) i) c).val = if c.val = 0 then d else c.val - 1 := by
  have h := slot_crossingWord (i := i) le_rfl c
  rw [List.take_of_length_le (by rw [length_crossingWord])] at h
  rw [h]
  have := c.isLt
  split_ifs <;> omega

/-- A depth of the word lies in one of its letters. -/
theorem exists_letter {w : List (Fin (d + 1 - 1) × Bool)} (hw : w.length = d) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ d) (hd : 0 < d) :
    ∃ j : Fin w.length, (j : ℝ) ≤ t ∧ t ≤ (j : ℝ) + 1 := by
  rcases h1.lt_or_eq with h | h
  · refine ⟨⟨⌊t⌋₊, by rw [hw]; exact (Nat.floor_lt h0).2 h⟩, Nat.floor_le h0, ?_⟩
    exact (Nat.lt_floor_add_one t).le
  · refine ⟨⟨d - 1, by rw [hw]; omega⟩, ?_, ?_⟩ <;>
      simp [h, Nat.cast_sub (show 1 ≤ d by omega)]

/-- The passed strands keep their order. -/
theorem strand_crossingWord_lt {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ d) {c c' : Fin (d + 1)}
    (hc : c.val ≠ 0) (hlt : c < c') :
    (strand (crossingWord (d + 1) i) c t).re < (strand (crossingWord (d + 1) i) c' t).re := by
  have hlt' : c.val < c'.val := hlt
  obtain ⟨j, hj0, hj1⟩ := exists_letter (length_crossingWord (i := i)) h0 h1
    (by have := c'.isLt; omega)
  have hjd : j.val < d := j.isLt.trans_eq length_crossingWord
  rw [strand_eq_halfTurn _ c j hj0 hj1, strand_eq_halfTurn _ c' j hj0 hj1]
  obtain ⟨e, -⟩ := get_crossingWord j
  have e1 := slot_crossingWord (i := i) hjd.le c
  have e2 := slot_crossingWord (i := i) hjd.le c'
  refine halfTurn_re_lt_of_lt _ ?_ ?_ _
  · rw [Fin.lt_def]
    split_ifs at e1 e2 <;> omega
  · rintro ⟨f1, f2⟩
    split_ifs at e1 e2 <;> omega

/-- The passing strand meets the strand `c` half way through the letter `c - 1`, and not before
or after. -/
theorem strand_crossingWord_zero {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ d) {c : Fin (d + 1)}
    (hc : c.val ≠ 0) :
    (t < c.val - 1 / 2 →
      (strand (crossingWord (d + 1) i) 0 t).re < (strand (crossingWord (d + 1) i) c t).re) ∧
    ((c.val : ℝ) - 1 / 2 < t →
      (strand (crossingWord (d + 1) i) c t).re < (strand (crossingWord (d + 1) i) 0 t).re) ∧
    (t = c.val - 1 / 2 →
      (strand (crossingWord (d + 1) i) 0 t).re = (strand (crossingWord (d + 1) i) c t).re ∧
      if c.val ≤ i then
        (strand (crossingWord (d + 1) i) c t).im < (strand (crossingWord (d + 1) i) 0 t).im
      else (strand (crossingWord (d + 1) i) 0 t).im <
          (strand (crossingWord (d + 1) i) c t).im) := by
  have hd : 0 < d := by have := c.isLt; omega
  have hcR : (1 : ℝ) ≤ c.val := by exact_mod_cast Nat.pos_of_ne_zero hc
  obtain ⟨j, hj0, hj1⟩ := exists_letter (length_crossingWord (i := i)) h0 h1 hd
  have hjd : j.val < d := j.isLt.trans_eq length_crossingWord
  rw [strand_eq_halfTurn _ c j hj0 hj1, strand_eq_halfTurn _ (0 : Fin (d + 1)) j hj0 hj1]
  obtain ⟨e, e'⟩ := get_crossingWord j
  have e1 := slot_crossingWord (i := i) hjd.le c
  have e0 := slot_crossingWord (i := i) hjd.le (0 : Fin (d + 1))
  rw [Fin.val_zero, if_pos rfl] at e0
  rw [if_neg hc] at e1
  rcases lt_trichotomy c.val (j.val + 1) with hcj | hcj | hcj
  · -- already passed
    rw [if_pos (by omega)] at e1
    have hcR' : (c.val : ℝ) ≤ j.val := by exact_mod_cast Nat.lt_succ_iff.1 hcj
    have hlt := halfTurn_re_lt_of_lt ((crossingWord (d + 1) i).get j)
      (show strandPerm ((crossingWord (d + 1) i).take j) c <
        strandPerm ((crossingWord (d + 1) i).take j) 0 by rw [Fin.lt_def]; omega)
      (by rintro ⟨f1, f2⟩; omega) (t - j)
    exact ⟨fun h => absurd h (by linarith), fun _ => hlt, fun h => absurd h (by linarith)⟩
  · -- being passed
    rw [if_neg (by omega)] at e1
    have hcR' : (c.val : ℝ) = j.val + 1 := by exact_mod_cast hcj
    have hk : (strandPerm ((crossingWord (d + 1) i).take j) 0).val =
        ((crossingWord (d + 1) i).get j).1.val := by omega
    have hk' : (strandPerm ((crossingWord (d + 1) i).take j) c).val =
        ((crossingWord (d + 1) i).get j).1.val + 1 := by omega
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact halfTurn_re_lt_of_smoothTransition_lt _ hk hk'
        (Real.smoothTransition_lt_half (by linarith))
    · exact halfTurn_re_lt_of_lt_smoothTransition _ hk hk'
        (Real.half_lt_smoothTransition (by linarith))
    · have hs : t - j = 1 / 2 := by linarith
      refine ⟨(halfTurn_re_eq_iff _ (fun f => by rw [Fin.ext_iff] at f; omega) _).2
        ⟨hs, Or.inl ⟨hk, hk'⟩⟩, ?_⟩
      have := halfTurn_im_lt ((crossingWord (d + 1) i).get j) hk hk'
        (s := t - j) (by linarith) (by linarith)
      simp only [e', decide_eq_true_eq] at this
      by_cases hi : j.val < i
      · rw [if_pos hi] at this
        rw [if_pos (by omega)]
        exact this
      · rw [if_neg hi] at this
        rw [if_neg (by omega)]
        exact this
  · -- still to come
    rw [if_neg (by omega)] at e1
    have hcR' : (j.val : ℝ) + 2 ≤ c.val := by exact_mod_cast hcj
    have hlt := halfTurn_re_lt_of_lt ((crossingWord (d + 1) i).get j)
      (show strandPerm ((crossingWord (d + 1) i).take j) 0 <
        strandPerm ((crossingWord (d + 1) i).take j) c by rw [Fin.lt_def]; omega)
      (by rintro ⟨f1, f2⟩; omega) (t - j)
    exact ⟨fun _ => hlt, fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩

/-- The angles of the closed braid over the first turn grow with the first coordinate. -/
theorem wordY_lt_of_re_lt {w : List (Fin (d + 1 - 1) × Bool)} (hw : w.length = d) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) {c c' : Fin (d + 1)}
    (h : (strand w c (d * (θ / (2 * Real.pi)))).re < (strand w c' (d * (θ / (2 * Real.pi)))).re) :
    wordY w c θ < wordY w c' θ := by
  simp only [wordY, strandPos_of_mem_Ico w _ hθ.1 hθ.2, pagePos, hw]
  exact Real.arctan_strictMono (by linarith)

/-- The depth of an angle of the first turn. -/
theorem depth_mem {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    0 ≤ (d : ℝ) * (θ / (2 * Real.pi)) ∧ (d : ℝ) * (θ / (2 * Real.pi)) ≤ d :=
  ⟨mul_nonneg (Nat.cast_nonneg d) (div_nonneg hθ.1 Real.two_pi_pos.le),
    mul_le_of_le_one_right (Nat.cast_nonneg d) ((div_le_one Real.two_pi_pos).2 hθ.2.le)⟩

/-- **The passed strands keep their order on the circle.** -/
theorem wordY_crossingWord_lt {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) {c c' : Fin (d + 1)}
    (hc : c.val ≠ 0) (hlt : c < c') :
    wordY (crossingWord (d + 1) i) c θ < wordY (crossingWord (d + 1) i) c' θ :=
  wordY_lt_of_re_lt length_crossingWord hθ
    (strand_crossingWord_lt (depth_mem hθ).1 (depth_mem hθ).2 hc hlt)

/-- **The passing strand** is below `c` on the circle before the angle `(2c - 1) π / d` and above
it afterwards. -/
theorem wordY_crossingWord_zero {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) {c : Fin (d + 1)}
    (hc : c.val ≠ 0) :
    (θ < (2 * c.val - 1) * Real.pi / d →
      wordY (crossingWord (d + 1) i) 0 θ < wordY (crossingWord (d + 1) i) c θ) ∧
    ((2 * c.val - 1) * Real.pi / d < θ →
      wordY (crossingWord (d + 1) i) c θ < wordY (crossingWord (d + 1) i) 0 θ) := by
  have hd : (0 : ℝ) < d := by
    have := c.isLt
    exact_mod_cast show 0 < d by omega
  have hpi := Real.two_pi_pos
  obtain ⟨h1, h2, -⟩ := strand_crossingWord_zero (i := i) (depth_mem hθ).1 (depth_mem hθ).2 hc
  constructor <;> intro h
  · refine wordY_lt_of_re_lt length_crossingWord hθ (h1 ?_)
    rw [mul_div_assoc', div_lt_iff₀ hpi]
    rw [lt_div_iff₀ hd] at h
    linarith
  · refine wordY_lt_of_re_lt length_crossingWord hθ (h2 ?_)
    rw [mul_div_assoc', lt_div_iff₀ hpi]
    rw [div_lt_iff₀ hd] at h
    linarith

/-- **The crossings**: where the passing strand meets `c` it is below it for the first `i` strands
and above it for the others. -/
theorem wordH_crossingWord {θ : ℝ} {c : Fin (d + 1)} (hc : c.val ≠ 0)
    (hθ : θ = (2 * c.val - 1) * Real.pi / d) :
    if c.val ≤ i then wordH (crossingWord (d + 1) i) 0 θ < wordH (crossingWord (d + 1) i) c θ
    else wordH (crossingWord (d + 1) i) c θ < wordH (crossingWord (d + 1) i) 0 θ := by
  have hdN : 0 < d := by have := c.isLt; omega
  have hd : (0 : ℝ) < d := by exact_mod_cast hdN
  have hcd : (c.val : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 c.isLt
  have hcR : (1 : ℝ) ≤ c.val := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hpi := Real.pi_pos
  have hθ' : θ ∈ Set.Ico 0 (2 * Real.pi) := by
    subst hθ
    exact ⟨div_nonneg (mul_nonneg (by linarith) hpi.le) hd.le,
      (div_lt_iff₀ hd).2 (by nlinarith)⟩
  obtain ⟨-, -, h⟩ := strand_crossingWord_zero (i := i) (depth_mem hθ').1 (depth_mem hθ').2 hc
  obtain ⟨-, h⟩ := h (by rw [hθ]; field_simp)
  simp only [wordH, strandPos_of_mem_Ico _ _ hθ'.1 hθ'.2, pagePos, length_crossingWord,
    neg_lt_neg_iff]
  exact h

/-- **Near the beginning of a turn** the strands are in the order of their slots. -/
theorem wordY_crossingWord_start {θ : ℝ} (hθ : |θ| * d < Real.pi) {c c' : Fin (d + 1)}
    (hlt : c < c') :
    wordY (crossingWord (d + 1) i) c θ < wordY (crossingWord (d + 1) i) c' θ := by
  have hlt' : c.val < c'.val := hlt
  have hc'd := c'.isLt
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast show 1 ≤ d by omega
  have hd0 : (0 : ℝ) < d := by linarith
  have hθ1 : |θ| < Real.pi := lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg θ) hd) hθ
  have hθ2 := abs_lt.1 hθ1
  rcases le_or_gt 0 θ with h0 | h0
  · have hI : θ ∈ Set.Ico 0 (2 * Real.pi) := ⟨h0, by linarith [Real.pi_pos]⟩
    rcases Nat.eq_zero_or_pos c.val with e | e
    · obtain rfl : c = 0 := Fin.ext e
      refine (wordY_crossingWord_zero hI (c := c') (by omega)).1 ?_
      rw [abs_of_nonneg h0] at hθ
      rw [lt_div_iff₀ hd0]
      have : (1 : ℝ) ≤ c'.val := by exact_mod_cast show 1 ≤ c'.val by omega
      nlinarith [Real.pi_pos]
    · exact wordY_crossingWord_lt hI (by omega) hlt
  · obtain ⟨a, rfl⟩ := (strandPerm (crossingWord (d + 1) i)).surjective c
    obtain ⟨b, rfl⟩ := (strandPerm (crossingWord (d + 1) i)).surjective c'
    rw [← wordY_add_two_pi, ← wordY_add_two_pi]
    have hI : θ + 2 * Real.pi ∈ Set.Ico 0 (2 * Real.pi) :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [strandPerm_crossingWord, strandPerm_crossingWord] at hlt'
    rcases Nat.eq_zero_or_pos b.val with e | e
    · obtain rfl : b = 0 := Fin.ext e
      have ha : a.val ≠ 0 := fun f => by simp [f] at hlt'
      refine (wordY_crossingWord_zero hI ha).2 ?_
      rw [abs_of_neg h0] at hθ
      rw [div_lt_iff₀ hd0]
      have : (a.val : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 a.isLt
      nlinarith [Real.pi_pos]
    · have := b.isLt
      refine wordY_crossingWord_lt hI (fun f => by simp [f, e.ne'] at hlt'; omega) ?_
      rw [Fin.lt_def]
      split_ifs at hlt' <;> omega

end Homfly.TorusLoop
