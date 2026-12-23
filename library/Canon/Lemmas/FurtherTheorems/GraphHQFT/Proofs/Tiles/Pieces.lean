/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Slit
import Canon.Lemmas.AlgebraicTopology.KanRealization.LiftSimplex

/-!
# A triangle cut into pieces about a slit

A triangle is cut into five triangles with two inner corners.  The segment between these is the
slit.  Where it is opened, the pieces on its two sides are pushed apart, up to a round disc in
suitable coordinates; the sides of the triangle do not move.

## Main definitions

* `FurtherTheorems.GraphHQFT.Piece`, `piecePlace`: the pieces.
* `FurtherTheorems.GraphHQFT.holeWidth`: half the width of the hole.

## Main results

* `FurtherTheorems.GraphHQFT.exists_piecePlace_eq`: the pieces cover the triangle less the hole.
-/

open Set
open DefectTQFT.SurgeryHQFT.OpenBook.Model (chord chord_nonneg chord_le chord_ne_zero
  continuous_chord)

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The pieces of a triangle: `none` on the side of the corners `0` and `1`, and for each of these
two the piece `some (b, true)` on the slit and the piece `some (b, false)` on the corner `2`. -/
abbrev Piece : Type :=
  Option (Bool × Bool)

/-- The corner among `0` and `1` that is not on the pieces `some (b, _)`. -/
def farCorner (b : Bool) : Fin 3 :=
  bif b then 1 else 0

/-- Half the width of the hole at a height. -/
def holeWidth (t : ℝ) : ℝ :=
  20 / 9 * chord ((2 / 9 - t) * (9 / 20))

theorem holeWidth_nonneg (t : ℝ) : 0 ≤ holeWidth t :=
  mul_nonneg (by norm_num) (chord_nonneg _)

theorem holeWidth_le (t : ℝ) : holeWidth t ≤ 1 / 9 := by
  have := chord_le ((2 / 9 - t) * (9 / 20))
  rw [holeWidth]
  linarith

theorem continuous_holeWidth : Continuous holeWidth :=
  continuous_const.mul (continuous_chord.comp (by fun_prop))

theorem holeWidth_eq_zero_iff {t : ℝ} : holeWidth t = 0 ↔ t ≤ 1 / 9 ∨ 1 / 3 ≤ t := by
  rw [holeWidth, mul_eq_zero, or_iff_right (by norm_num), ← not_iff_not, ← ne_eq, chord_ne_zero,
    abs_lt, not_or, not_le, not_le]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- The factor by which a point of a piece comes closer to the side of the triangle. -/
def squeeze (χ : Bool) (t : ℝ) : ℝ :=
  bif χ then 1 - holeWidth t / max (1 - t) (2 / 3) else 1

theorem squeeze_mem (χ : Bool) (t : ℝ) : squeeze χ t ∈ Icc (5 / 6 : ℝ) 1 := by
  have hm : 2 / 3 ≤ max (1 - t) (2 / 3) := le_max_right _ _
  have h₀ : 0 ≤ holeWidth t / max (1 - t) (2 / 3) := div_nonneg (holeWidth_nonneg t) (by linarith)
  have h₁ : holeWidth t / max (1 - t) (2 / 3) ≤ 1 / 6 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [holeWidth_le t]
  cases χ
  · exact ⟨by norm_num [squeeze], le_rfl⟩
  · exact ⟨by simp only [squeeze, cond_true]; linarith, by simp only [squeeze, cond_true]; linarith⟩

theorem continuous_squeeze (χ : Bool) : Continuous (squeeze χ) := by
  cases χ
  · exact continuous_const
  · exact continuous_const.sub (continuous_holeWidth.div (by fun_prop) fun t =>
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 3) (le_max_right _ _)).ne')

theorem squeeze_mul {t : ℝ} : squeeze true t * (1 - t) = 1 - t - holeWidth t := by
  by_cases h : holeWidth t = 0
  · simp [squeeze, h]
  · rw [holeWidth_eq_zero_iff, not_or, not_le, not_le] at h
    have : 0 < 1 - t := by linarith [h.2]
    rw [squeeze, cond_true, max_eq_left (by linarith [h.2])]
    field_simp

theorem squeeze_eq_one {χ : Bool} {t : ℝ} (h : holeWidth t = 0) : squeeze χ t = 1 := by
  cases χ <;> simp [squeeze, h]

/-- The weight of a point of a piece at the far corner, before the slit is opened. -/
def pieceFar (c : Bool) (y : Fin 3 → ℝ) : ℝ :=
  bif c then y 1 / 3 + 4 * y 2 / 9 else y 2 / 3

/-- The weight of a point of a piece at the corner `2`. -/
def pieceHeight (c : Bool) (y : Fin 3 → ℝ) : ℝ :=
  bif c then y 1 / 3 + y 2 / 9 else y 1 + y 2 / 3

/-- The weights of a point of a piece in the triangle, with the slit opened if `χ` holds. -/
def pieceWeight (χ : Bool) : Piece → (Fin 3 → ℝ) → Fin 3 → ℝ
  | none, y => ![y 0 + 4 * y 2 / 9, y 1 + 4 * y 2 / 9, y 2 / 9]
  | some (b, c), y =>
    ![bif b then 1 - pieceFar c y * squeeze χ (pieceHeight c y) - pieceHeight c y
        else pieceFar c y * squeeze χ (pieceHeight c y),
      bif b then pieceFar c y * squeeze χ (pieceHeight c y)
        else 1 - pieceFar c y * squeeze χ (pieceHeight c y) - pieceHeight c y,
      pieceHeight c y]

theorem sum_three (y : stdSimplex ℝ (Fin 3)) : y 0 + y 1 + y 2 = 1 :=
  (Fin.sum_univ_three _).symm.trans y.2.2

/-- A point of a triangle is known by two weights. -/
theorem ext_farCorner {w w' : stdSimplex ℝ (Fin 3)} (b : Bool)
    (h : w (farCorner b) = w' (farCorner b)) (h₂ : w 2 = w' 2) : w = w' := by
  have hs := sum_three w
  have hs' := sum_three w'
  refine stdSimplex.ext (funext fun i => ?_)
  cases b <;> fin_cases i <;> simp only [farCorner, cond_true, cond_false] at h <;>
    simp <;> linarith

theorem pieceFar_height (c : Bool) (y : stdSimplex ℝ (Fin 3)) :
    0 ≤ pieceFar c y ∧ 0 ≤ pieceHeight c y ∧ 2 * pieceFar c y + pieceHeight c y = 1 - y 0 := by
  have h := sum_three y
  have h₁ := stdSimplex.zero_le y 1
  have h₂ := stdSimplex.zero_le y 2
  cases c <;> simp only [pieceFar, pieceHeight, cond_true, cond_false] <;>
    refine ⟨by linarith, by linarith, by linarith⟩

theorem pieceWeight_mem (χ : Bool) (p : Piece) (y : stdSimplex ℝ (Fin 3)) :
    pieceWeight χ p y ∈ stdSimplex ℝ (Fin 3) := by
  have h := sum_three y
  have h₀ := stdSimplex.zero_le y 0
  have h₁ := stdSimplex.zero_le y 1
  have h₂ := stdSimplex.zero_le y 2
  rcases p with - | ⟨b, c⟩
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [pieceWeight] <;> linarith
    · simp [pieceWeight, Fin.sum_univ_three]
      linarith
  · obtain ⟨hf, ht, hs⟩ := pieceFar_height c y
    obtain ⟨hk, hk'⟩ := squeeze_mem χ (pieceHeight c y)
    have h₃ : 0 ≤ pieceFar c y * squeeze χ (pieceHeight c y) := mul_nonneg hf (by linarith)
    have h₄ : pieceFar c y * squeeze χ (pieceHeight c y) ≤ pieceFar c y :=
      mul_le_of_le_one_right hf hk'
    refine ⟨fun i => ?_, ?_⟩
    · cases b <;> fin_cases i <;> simp [pieceWeight] <;> linarith
    · cases b <;> simp [pieceWeight, Fin.sum_univ_three] <;> ring

theorem continuous_pieceWeight (χ : Bool) (p : Piece) : Continuous (pieceWeight χ p) := by
  have hf : ∀ c, Continuous (pieceFar c)
    | false => show Continuous fun y : Fin 3 → ℝ => y 2 / 3 by fun_prop
    | true => show Continuous fun y : Fin 3 → ℝ => y 1 / 3 + 4 * y 2 / 9 by fun_prop
  have ht : ∀ c, Continuous (pieceHeight c)
    | false => show Continuous fun y : Fin 3 → ℝ => y 1 + y 2 / 3 by fun_prop
    | true => show Continuous fun y : Fin 3 → ℝ => y 1 / 3 + y 2 / 9 by fun_prop
  rcases p with - | ⟨b, c⟩
  · refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [pieceWeight] <;> fun_prop
  · have hv := (hf c).mul ((continuous_squeeze χ).comp (ht c))
    refine continuous_pi fun i => ?_
    cases b <;> fin_cases i
    exacts [hv, (continuous_const.sub hv).sub (ht c), ht c, (continuous_const.sub hv).sub (ht c),
      hv, ht c]

/-- A piece in the triangle. -/
def piecePlace (χ : Bool) (p : Piece) : C(stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 3)) where
  toFun y := ⟨pieceWeight χ p y, pieceWeight_mem χ p y⟩
  continuous_toFun :=
    ((continuous_pieceWeight χ p).comp continuous_subtype_val).subtype_mk _

section Equal

variable {χ b c c' : Bool} {y y' : stdSimplex ℝ (Fin 3)}

theorem piecePlace_far (χ b c : Bool) (y : stdSimplex ℝ (Fin 3)) :
    piecePlace χ (some (b, c)) y (farCorner b) = pieceFar c y * squeeze χ (pieceHeight c y) := by
  cases b <;> rfl

theorem piecePlace_two (χ b c : Bool) (y : stdSimplex ℝ (Fin 3)) :
    piecePlace χ (some (b, c)) y 2 = pieceHeight c y :=
  rfl

theorem piecePlace_none (χ b : Bool) (y : stdSimplex ℝ (Fin 3)) :
    piecePlace χ none y (farCorner b) = y (farCorner b) + 4 * y 2 / 9 := by
  cases b <;> rfl

/-- Equal points of two pieces on one side of the slit. -/
theorem eq_of_piecePlace_eq
    (h : piecePlace χ (some (b, c)) y = piecePlace χ (some (b, c')) y') :
    pieceFar c y = pieceFar c' y' ∧ pieceHeight c y = pieceHeight c' y' := by
  have h₂ : pieceHeight c y = pieceHeight c' y' := congrArg (fun w : stdSimplex ℝ (Fin 3) => w 2) h
  refine ⟨?_, h₂⟩
  have h₁ := congrArg (fun w : stdSimplex ℝ (Fin 3) => w (farCorner b)) h
  simp only [piecePlace_far, h₂] at h₁
  exact mul_right_cancel₀ (by linarith [(squeeze_mem χ (pieceHeight c' y')).1] :
    squeeze χ (pieceHeight c' y') ≠ 0) h₁

/-- Equal points of two pieces on the two sides of the slit. -/
theorem eq_zero_of_piecePlace_eq
    (h : piecePlace χ (some (b, c)) y = piecePlace χ (some (!b, c')) y') :
    y 0 = 0 ∧ y' 0 = 0 ∧ pieceFar c y = pieceFar c' y' ∧ pieceHeight c y = pieceHeight c' y' ∧
      (χ = true → holeWidth (pieceHeight c y) = 0) := by
  have h₂ : pieceHeight c y = pieceHeight c' y' := congrArg (fun w : stdSimplex ℝ (Fin 3) => w 2) h
  obtain ⟨hf, ht, hs⟩ := pieceFar_height c y
  obtain ⟨-, -, hs'⟩ := pieceFar_height c' y'
  have hsum : (pieceFar c y + pieceFar c' y') * squeeze χ (pieceHeight c y) =
      1 - pieceHeight c y := by
    have h₁ := congrArg (fun w : stdSimplex ℝ (Fin 3) => w (farCorner b)) h
    have h₃ : piecePlace χ (some (!b, c')) y' (farCorner b) =
        1 - pieceFar c' y' * squeeze χ (pieceHeight c' y') - pieceHeight c' y' := by
      cases b <;> rfl
    simp only [piecePlace_far, h₃, ← h₂] at h₁
    linarith
  obtain ⟨hk, hk'⟩ := squeeze_mem χ (pieceHeight c y)
  have h₀ := stdSimplex.zero_le y 0
  have h₀' := stdSimplex.zero_le y' 0
  rw [← h₂] at hs'
  have ht' : pieceHeight c y ≤ 1 := by linarith
  have hz : y 0 + y' 0 = 0 := by nlinarith
  have hy : y 0 = 0 := by linarith
  have hy' : y' 0 = 0 := by linarith
  refine ⟨hy, hy', by linarith, h₂, fun hχ => ?_⟩
  subst hχ
  have := squeeze_mul (t := pieceHeight c y)
  nlinarith

/-- Equal points of a piece on the slit or on the corner `2` and of the other piece. -/
theorem eq_of_piecePlace_eq_none (h : piecePlace χ (some (b, c)) y = piecePlace χ none y') :
    pieceFar c y = y' (farCorner b) + 4 * y' 2 / 9 ∧ pieceHeight c y = y' 2 / 9 := by
  have h₂ : pieceHeight c y = y' 2 / 9 := congrArg (fun w : stdSimplex ℝ (Fin 3) => w 2) h
  refine ⟨?_, h₂⟩
  have h₁ := congrArg (fun w : stdSimplex ℝ (Fin 3) => w (farCorner b)) h
  simp only [piecePlace_far, piecePlace_none] at h₁
  have h₃ : y' 2 ≤ 1 := stdSimplex.le_one y' 2
  rwa [squeeze_eq_one (holeWidth_eq_zero_iff.2 (.inl (by linarith))), mul_one] at h₁

/-- A point of a piece is known by its two weights. -/
theorem piecePlace_eq (h₁ : pieceFar c y = pieceFar c' y')
    (h₂ : pieceHeight c y = pieceHeight c' y') :
    piecePlace χ (some (b, c)) y = piecePlace χ (some (b, c')) y' :=
  Subtype.ext (by
    show pieceWeight χ (some (b, c)) y = pieceWeight χ (some (b, c')) y'
    simp only [pieceWeight, h₁, h₂])

/-- The two sides of the segment from the slit to the corner `2`, and of the closed slit. -/
theorem piecePlace_not (h : y 0 = 0) (hχ : χ = true → holeWidth (pieceHeight c y) = 0) :
    piecePlace χ (some (b, c)) y = piecePlace χ (some (!b, c)) y := by
  have hs : squeeze χ (pieceHeight c y) = 1 := by
    cases χ
    exacts [rfl, squeeze_eq_one (hχ rfl)]
  have := (pieceFar_height c y).2.2
  refine Subtype.ext ?_
  show pieceWeight χ (some (b, c)) y = pieceWeight χ (some (!b, c)) y
  cases b <;> simp only [pieceWeight, hs, mul_one, Bool.not_true, Bool.not_false, cond_true,
    cond_false] <;> rw [show 1 - pieceFar c y - pieceHeight c y = pieceFar c y by linarith]

end Equal

/-- The hole: a round disc in the coordinates `w 2` and `w 0 - w 1`. -/
def hole : Set (stdSimplex ℝ (Fin 3)) :=
  {w | |w 0 - w 1| < holeWidth (w 2)}

/-- The hole is inside the triangle. -/
theorem pos_of_mem_hole {w : stdSimplex ℝ (Fin 3)} (h : w ∈ hole) (j : Fin 3) : 0 < w j := by
  have h' : |w 0 - w 1| < holeWidth (w 2) := h
  have ht := mt holeWidth_eq_zero_iff.2 ((abs_nonneg _).trans_lt h').ne'
  rw [not_or, not_le, not_le] at ht
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (h'.trans_le (holeWidth_le _))
  have hs := sum_three w
  fin_cases j <;> simp <;> linarith [ht.1, ht.2]

/-- The pieces do not meet the hole. -/
theorem piecePlace_notMem_hole (p : Piece) (y : stdSimplex ℝ (Fin 3)) :
    piecePlace true p y ∉ hole := by
  rcases p with - | ⟨b, c⟩
  · intro h
    have h₂ : y 2 ≤ 1 := stdSimplex.le_one y 2
    have h₀ : holeWidth (y 2 / 9) = 0 := holeWidth_eq_zero_iff.2 (.inl (by linarith))
    exact absurd (abs_nonneg _) (not_le.2 ((show |_| < holeWidth (y 2 / 9) from h).trans_eq h₀))
  · obtain ⟨hf, ht, hs⟩ := pieceFar_height c y
    have h₀ := stdSimplex.zero_le y 0
    have h₁ := squeeze_mul (t := pieceHeight c y)
    have h₂ := (squeeze_mem true (pieceHeight c y)).1
    have h₃ : holeWidth (pieceHeight c y) ≤
        1 - pieceHeight c y - 2 * (pieceFar c y * squeeze true (pieceHeight c y)) := by
      nlinarith
    refine not_lt.2 (h₃.trans ?_)
    cases b
    · refine le_trans (le_of_eq ?_) (neg_le_abs _)
      show _ = -(pieceFar c y * squeeze true (pieceHeight c y) -
        (1 - pieceFar c y * squeeze true (pieceHeight c y) - pieceHeight c y))
      ring
    · refine le_trans (le_of_eq ?_) (le_abs_self _)
      show _ = 1 - pieceFar c y * squeeze true (pieceHeight c y) - pieceHeight c y -
        pieceFar c y * squeeze true (pieceHeight c y)
      ring

/-- **The pieces cover the triangle**, or the triangle less the hole. -/
theorem exists_piecePlace_eq {χ : Bool} {w : stdSimplex ℝ (Fin 3)} (hw : χ = true → w ∉ hole) :
    ∃ p y, piecePlace χ p y = w := by
  have hsum := sum_three w
  have h₀ := stdSimplex.zero_le w 0
  have h₁ := stdSimplex.zero_le w 1
  have h₂ := stdSimplex.zero_le w 2
  obtain ⟨b, hb, hbw⟩ : ∃ b, 2 * w (farCorner b) + |w 0 - w 1| + w 2 = 1 ∧
      w (farCorner b) + w (farCorner !b) + w 2 = 1 := by
    rcases le_total (w 0) (w 1) with h | h
    · exact ⟨false, by rw [abs_of_nonpos (by linarith)]; show 2 * w 0 + _ + _ = _; linarith,
        by show w 0 + w 1 + w 2 = 1; linarith⟩
    · exact ⟨true, by rw [abs_of_nonneg (by linarith)]; show 2 * w 1 + _ + _ = _; linarith,
        by show w 1 + w 0 + w 2 = 1; linarith⟩
  have hw₀ := stdSimplex.zero_le w (farCorner b)
  set s := squeeze χ (w 2) with hs
  obtain ⟨hs₀, hs₁⟩ := squeeze_mem χ (w 2)
  rw [← hs] at hs₀ hs₁
  set v := w (farCorner b) / s with hv
  have hvs : v * s = w (farCorner b) := div_mul_cancel₀ _ (by linarith)
  have hv₀ : 0 ≤ v := div_nonneg hw₀ (by linarith)
  have hvw : 2 * v + w 2 ≤ 1 := by
    have : 2 * (v * s) ≤ s * (1 - w 2) := by
      rw [hvs]
      cases χ
      · simp only [squeeze, cond_false] at hs
        rw [hs]
        linarith [abs_nonneg (w 0 - w 1)]
      · rw [hs, squeeze_mul]
        have := not_lt.1 (show ¬|w 0 - w 1| < holeWidth (w 2) from hw rfl)
        linarith
    nlinarith
  rcases le_total v (w 2) with hvt | hvt
  · refine ⟨some (b, false), ⟨![1 - 2 * v - w 2, w 2 - v, 3 * v], fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; ring
    have ht : w 2 - v + 3 * v / 3 = w 2 := by ring
    refine ext_farCorner b ((piecePlace_far _ _ _ _).trans ?_) ht
    show 3 * v / 3 * squeeze χ (w 2 - v + 3 * v / 3) = _
    rw [ht, mul_div_cancel_left₀ v (by norm_num), hvs]
  rcases le_total v (4 * w 2) with hvt' | hvt'
  · refine ⟨some (b, true), ⟨![1 - 2 * v - w 2, 4 * w 2 - v, 3 * (v - w 2)], fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; ring
    have ht : (4 * w 2 - v) / 3 + 3 * (v - w 2) / 9 = w 2 := by ring
    refine ext_farCorner b ((piecePlace_far _ _ _ _).trans ?_) ht
    show ((4 * w 2 - v) / 3 + 4 * (3 * (v - w 2)) / 9) *
      squeeze χ ((4 * w 2 - v) / 3 + 3 * (v - w 2) / 9) = _
    rw [ht, ← hvs]
    ring
  · have hs' : s = 1 := squeeze_eq_one (holeWidth_eq_zero_iff.2 (.inl (by linarith)))
    rw [hs', mul_one] at hvs
    have hv' : 4 * w 2 ≤ w (farCorner !b) := by linarith
    rw [hvs] at hvt'
    refine ⟨none, ⟨![w 0 - 4 * w 2, w 1 - 4 * w 2, 9 * w 2], fun i => ?_, ?_⟩, ?_⟩
    · cases b <;> fin_cases i <;> simp [farCorner] at hvt' hv' ⊢ <;> linarith
    · simp [Fin.sum_univ_three]; linarith
    refine stdSimplex.ext (funext fun i => ?_)
    fin_cases i
    · show w 0 - 4 * w 2 + 4 * (9 * w 2) / 9 = w 0
      ring
    · show w 1 - 4 * w 2 + 4 * (9 * w 2) / 9 = w 1
      ring
    · show 9 * w 2 / 9 = w 2
      ring

end FurtherTheorems.GraphHQFT

end
