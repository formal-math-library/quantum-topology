/-
The turning of the curves of two letters in a ladder.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.LadderSum
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.StrandColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.TurnAngle
import Canon.LinkPoly.FoamEvaluation.Ladder
import Canon.LinkPoly.MOYEvaluation

/-!
# The turning in a ladder

The segments of a ladder carry sets of letters.  The exterior angles at its four inner vertices,
each taken as often as curves of two letters turn there, add up to the angles of the four ends and a
multiple of `2π`.

## Main results

* `GlFoam.ladder_turning`
-/

namespace GlFoam

open QuantumGroup.ExteriorWebs

variable {N : ℕ}

section HalfTurns

open Complex

/-- The quotient of a reversed direction by another direction. -/
theorem neg_div_direction (u w : ℝ × ℝ) : equivRealProd.symm (-w) / equivRealProd.symm u =
    -(equivRealProd.symm w / equivRealProd.symm u) := by
  rw [← neg_div]
  rfl

/-- The imaginary part of the quotient of two directions. -/
theorem im_div_direction (u w : ℝ × ℝ) : (equivRealProd.symm w / equivRealProd.symm u).im =
    planeCross u w / normSq (equivRealProd.symm u) := by
  rw [div_im, ← sub_div]
  simp [planeCross]
  ring

/-- A direction that is not parallel to another one is not zero. -/
theorem normSq_pos_of_planeCross {u w : ℝ × ℝ} (h : planeCross u w ≠ 0) :
    0 < normSq (equivRealProd.symm u) := by
  refine normSq_pos.2 fun h0 ↦ h ?_
  have h1 : u.1 = 0 := congrArg re h0
  have h2 : u.2 = 0 := congrArg im h0
  simp [planeCross, h1, h2]

/-- Reversing a direction to the left of another one lowers the exterior angle by a half turn. -/
theorem turnAngle_neg_of_pos {u w : ℝ × ℝ} (h : 0 < planeCross u w) :
    turnAngle u (-w) = turnAngle u w - Real.pi := by
  rw [turnAngle, neg_div_direction, arg_neg_eq_arg_sub_pi_of_im_pos, turnAngle]
  rw [im_div_direction]
  exact div_pos h (normSq_pos_of_planeCross h.ne')

/-- Reversing a direction to the right of another one raises the exterior angle by a half turn. -/
theorem turnAngle_neg_of_neg {u w : ℝ × ℝ} (h : planeCross u w < 0) :
    turnAngle u (-w) = turnAngle u w + Real.pi := by
  rw [turnAngle, neg_div_direction, arg_neg_eq_arg_add_pi_of_im_neg, turnAngle]
  rw [im_div_direction]
  exact div_neg_of_neg_of_pos h (normSq_pos_of_planeCross h.ne)

/-- Reversing either direction has the same effect on the exterior angle. -/
theorem turnAngle_neg_left (u w : ℝ × ℝ) : turnAngle (-u) w = turnAngle u (-w) := by
  rw [turnAngle, turnAngle, neg_div_direction, ← div_neg]
  rfl

end HalfTurns

section Letters

open Finset

/-- The letters outside a union, seen from one of its parts. -/
theorem crossDiff_compl_union {X Y : Finset (Fin N)} (h : Disjoint X Y) :
    crossDiff X (X ∪ Y)ᶜ = letterWeight X - crossDiff X Y := by
  have hd : Disjoint Y (X ∪ Y)ᶜ :=
    (disjoint_compl_right (a := X ∪ Y)).mono_left subset_union_right
  have hc : Y ∪ (X ∪ Y)ᶜ = Xᶜ := by
    ext i
    have : i ∈ X → i ∉ Y := fun hi ↦ disjoint_left.1 h hi
    simp only [mem_union, mem_compl]
    tauto
  rw [← crossDiff_compl, ← hc]
  simp only [crossDiff, cross_union_right X hd, cross_union_left hd, Nat.cast_add]
  ring

/-- The letters outside a thick edge, seen from one of its two parts. -/
theorem crossDiff_inter_union {X Y Z : Finset (Fin N)} (h : Disjoint X Y) (hZ : X ∪ Y = Z) :
    crossDiff (X ∩ Z) (X ∪ Z)ᶜ = letterWeight X - crossDiff X Y := by
  subst hZ
  rw [inter_eq_left.2 subset_union_left, union_eq_right.2 subset_union_left,
    crossDiff_compl_union h]

/-- The signed number of pairs of letters in disjoint sets, by the pairs in increasing order. -/
theorem crossDiff_eq_two_mul {X Y : Finset (Fin N)} (h : Disjoint X Y) :
    crossDiff X Y = 2 * cross X Y - X.card * Y.card := by
  have : (cross X Y + cross Y X : ℤ) = X.card * Y.card := mod_cast cross_add_cross h
  rw [crossDiff]
  linarith

/-- Four sets of letters that meet at the four vertices of a ladder. -/
theorem two_mul_ladderExponent {A S T C D : Finset (Fin N)} (hA : Disjoint A S) (hS : Disjoint S T)
    (hD : Disjoint D T) (hC : Disjoint C D) (h : C ∪ D = A ∪ S) (hcard : C.card = (S ∪ T).card) :
    2 * ladderExponent A (S ∪ T) C S =
      crossDiff A S + crossDiff S T + crossDiff C D + crossDiff D T := by
  have h1 : (C.card + D.card : ℤ) = A.card + S.card := by
    exact_mod_cast (card_union_of_disjoint hC).symm.trans
      ((congrArg card h).trans (card_union_of_disjoint hA))
  have h2 : (C.card : ℤ) = S.card + T.card := by
    exact_mod_cast hcard.trans (card_union_of_disjoint hS)
  rw [ladderExponent, ← h, union_sdiff_cancel_left hS, union_sdiff_cancel_left hC,
    card_union_of_disjoint hS, crossDiff_eq_two_mul hA, crossDiff_eq_two_mul hS,
    crossDiff_eq_two_mul hC, crossDiff_eq_two_mul hD]
  obtain hd : (D.card : ℤ) = A.card - T.card := by linarith
  rw [h2, hd]
  push_cast
  ring

end Letters

section Sums

/-- The pairs of consecutive segments of a ladder. -/
theorem ladder_sum_follow (f : Fin 8 → Fin 8 → ℝ) :
    (∑ i, ∑ j, if ladderTarget i = ladderSource j then f i j else 0) =
      f 0 2 + f 4 2 + f 1 3 + f 1 4 + f 3 6 + f 5 6 + f 2 5 + f 2 7 := by
  simp [Fin.sum_univ_eight, ladderTarget, ladderSource]
  ring

/-- The pairs of segments of a ladder that end together. -/
theorem ladder_sum_merge (f : Fin 8 → Fin 8 → ℝ) :
    (∑ i, ∑ j, if i ≠ j ∧ ladderTarget i = ladderTarget j then f i j else 0) =
      f 0 4 + f 4 0 + f 3 5 + f 5 3 := by
  simp [Fin.sum_univ_eight, ladderTarget]
  ring

/-- The pairs of segments of a ladder that start together. -/
theorem ladder_sum_split (f : Fin 8 → Fin 8 → ℝ) :
    (∑ i, ∑ j, if i ≠ j ∧ ladderSource i = ladderSource j then f i j else 0) =
      f 3 4 + f 4 3 + f 5 7 + f 7 5 := by
  simp [Fin.sum_univ_eight, ladderSource]

end Sums

/-- The direction of a segment of a ladder. -/
noncomputable def ladderDir (BL BR TR TL : ℝ × ℝ) (i : Fin 8) : ℝ × ℝ :=
  ladderNode BL BR TR TL (ladderTarget i) - ladderNode BL BR TR TL (ladderSource i)

/-- The directions of the segments of a ladder in terms of its two strands, which cross at the
fractions `s` and `t` of their lengths. -/
theorem exists_ladderDir_eq {BL BR TR TL : ℝ × ℝ}
    (h : (openSegment ℝ BL TR ∩ openSegment ℝ BR TL).Nonempty) :
    ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ ∀ i, ladderDir BL BR TR TL i =
      (![1 + 2 * s, 1 - 2 * s, 4 * s, 4 * (1 - s), -4 * s, 4 * (1 - s), 3 - 2 * s,
          2 * s - 1] i / 8) • (TR - BL) +
        (![1 - 2 * t, 1 + 2 * t, 4 * (1 - t), 4 * t, 4 * t, 4 * (t - 1), 2 * t - 1,
          3 - 2 * t] i / 8) • (TL - BR) := by
  obtain ⟨z, ⟨s', s, hs', hs, hs1, rfl⟩, t', t, ht', ht, ht1, hz⟩ := h
  obtain rfl : s' = 1 - s := by linarith
  obtain rfl : t' = 1 - t := by linarith
  refine ⟨s, t, hs, by linarith, ht, by linarith, fun i ↦ ?_⟩
  have hc : ladderCentre BL BR TR TL = (1 / 4 : ℝ) • (BL + BR + TR + TL) := by
    ext <;> simp [ladderCentre] <;> ring
  have hh (P Q : ℝ × ℝ) : halfway P Q = (1 / 2 : ℝ) • (P + Q) := by
    ext <;> simp [halfway] <;> ring
  simp only [ladderDir, ladderNode, hc, hh]
  fin_cases i <;> simp [ladderTarget, ladderSource]
  · linear_combination (norm := module) (1 / 4 : ℝ) • hz
  · linear_combination (norm := module) (-1 / 4 : ℝ) • hz
  · linear_combination (norm := module) (1 / 2 : ℝ) • hz
  · linear_combination (norm := module) (-1 / 2 : ℝ) • hz
  · linear_combination (norm := module) (-1 / 2 : ℝ) • hz
  · linear_combination (norm := module) (-1 / 2 : ℝ) • hz
  · linear_combination (norm := module) (-1 / 4 : ℝ) • hz
  · linear_combination (norm := module) (1 / 4 : ℝ) • hz

/-- The area of two directions in terms of two others. -/
theorem planeCross_smul_add (p q : ℝ × ℝ) (a b c d : ℝ) :
    planeCross (a • p + b • q) (c • p + d • q) = (a * d - b * c) * planeCross p q := by
  simp [planeCross]
  ring

/-- The exterior angle between two directions on the side of the sum of `p` and `q`, given by a
linear form with the values `A` and `B` at `p` and `q`. -/
theorem turnAngle_smul_add {p q : ℝ × ℝ} (h : 0 < planeCross p q) (A B : ℝ) {a b c d : ℝ}
    (hm : 0 < A + B) (hu : 0 < A * a + B * b) (hw : 0 < A * c + B * d) :
    turnAngle (a • p + b • q) (c • p + d • q) =
      turnAngle (p + q) (c • p + d • q) - turnAngle (p + q) (a • p + b • q) := by
  apply turnAngle_eq_sub (a := A * q.2 - B * p.2) (b := B * p.1 - A * q.1)
  · refine (mul_pos hm h).trans_eq ?_
    simp [planeCross]
    ring
  · refine (mul_pos hu h).trans_eq ?_
    simp [planeCross]
    ring
  · refine (mul_pos hw h).trans_eq ?_
    simp [planeCross]
    ring

/-- **The turning in a ladder.**  The strands from `BL` to `TR` and from `BR` to `TL` cross, the
second one from the right to the left.  The sum of the exterior angles of the curves of two letters
at the inner vertices of the ladder is given by the angles of its ends with the direction `m`
between the strands and by `GlFoam.ladderExponent`. -/
theorem ladder_turning {BL BR TR TL : ℝ × ℝ} (hdet : 0 < planeCross (TR - BL) (TL - BR))
    (hmeet : (openSegment ℝ BL TR ∩ openSegment ℝ BR TL).Nonempty) {X : Fin 8 → Finset (Fin N)}
    (h4 : Disjoint (X 0) (X 4)) (h4' : X 0 ∪ X 4 = X 2) (h5 : Disjoint (X 4) (X 3))
    (h5' : X 4 ∪ X 3 = X 1) (h6 : Disjoint (X 5) (X 3)) (h6' : X 5 ∪ X 3 = X 6)
    (h7 : Disjoint (X 7) (X 5)) (h7' : X 7 ∪ X 5 = X 2) (hcard : (X 7).card = (X 1).card)
    {m : ℝ × ℝ}
    (hm : m = (TR - BL) + (TL - BR)) :
    (∑ i, ∑ j, if ladderTarget i = ladderSource j then (crossDiff (X i ∩ X j) (X i ∪ X j)ᶜ : ℝ) *
        turnAngle (ladderDir BL BR TR TL i) (ladderDir BL BR TR TL j) else 0) +
      (∑ i, ∑ j, if i ≠ j ∧ ladderTarget i = ladderTarget j then (cross (X i) (X j) : ℝ) *
        turnAngle (ladderDir BL BR TR TL i) (-ladderDir BL BR TR TL j) else 0) +
      (∑ i, ∑ j, if i ≠ j ∧ ladderSource i = ladderSource j then (cross (X j) (X i) : ℝ) *
        turnAngle (-ladderDir BL BR TR TL i) (ladderDir BL BR TR TL j) else 0) =
    letterWeight (X 6) * turnAngle m (ladderDir BL BR TR TL 6) +
      letterWeight (X 7) * turnAngle m (ladderDir BL BR TR TL 7) -
      letterWeight (X 0) * turnAngle m (ladderDir BL BR TR TL 0) -
      letterWeight (X 1) * turnAngle m (ladderDir BL BR TR TL 1) -
      2 * Real.pi * ladderExponent (X 0) (X 1) (X 7) (X 4) := by
  subst hm
  obtain ⟨s, t, hs, hs', ht, ht', hdir⟩ := exists_ladderDir_eq hmeet
  set d := ladderDir BL BR TR TL
  set p := TR - BL
  set q := TL - BR
  set α := ![1 + 2 * s, 1 - 2 * s, 4 * s, 4 * (1 - s), -4 * s, 4 * (1 - s), 3 - 2 * s, 2 * s - 1]
  set β := ![1 - 2 * t, 1 + 2 * t, 4 * (1 - t), 4 * t, 4 * t, 4 * (t - 1), 2 * t - 1, 3 - 2 * t]
  set θ : Fin 8 → ℝ := fun i ↦ turnAngle (p + q) (d i) with hθ
  -- the angles
  have hA {i j : Fin 8} (A B : ℝ) (h : 0 < A + B) (hi : 0 < A * α i + B * β i)
      (hj : 0 < A * α j + B * β j) : turnAngle (d i) (d j) = θ j - θ i := by
    rw [hdir i, hdir j, hθ]
    simp only [hdir]
    exact turnAngle_smul_add hdet A B h (by linarith) (by linarith)
  have hB {i j : Fin 8} (A B : ℝ) (h : 0 < A + B) (hi : 0 < A * α i + B * β i)
      (hj : 0 < A * α j + B * β j) (hij : 0 < α i * β j - β i * α j) :
      turnAngle (d i) (-d j) = θ j - θ i - Real.pi ∧
        turnAngle (d j) (-d i) = θ i - θ j + Real.pi := by
    have hc : 0 < planeCross (d i) (d j) := by
      rw [hdir i, hdir j, planeCross_smul_add]
      exact mul_pos (by linarith) hdet
    have hc' : planeCross (d j) (d i) = -planeCross (d i) (d j) := by
      simp only [planeCross]
      ring
    rw [turnAngle_neg_of_pos hc, turnAngle_neg_of_neg (by linarith), hA A B h hi hj,
      hA A B h hj hi]
    exact ⟨rfl, rfl⟩
  have a02 : turnAngle (d 0) (d 2) = θ 2 - θ 0 := by apply hA 1 0 <;> simp [α, β] <;> linarith
  have a36 : turnAngle (d 3) (d 6) = θ 6 - θ 3 := by apply hA 1 0 <;> simp [α, β] <;> linarith
  have a56 : turnAngle (d 5) (d 6) = θ 6 - θ 5 := by apply hA 1 0 <;> simp [α, β] <;> linarith
  have a25 : turnAngle (d 2) (d 5) = θ 5 - θ 2 := by apply hA 1 0 <;> simp [α, β] <;> linarith
  have a42 : turnAngle (d 4) (d 2) = θ 2 - θ 4 := by apply hA 0 1 <;> simp [α, β] <;> linarith
  have a13 : turnAngle (d 1) (d 3) = θ 3 - θ 1 := by apply hA 0 1 <;> simp [α, β] <;> linarith
  have a14 : turnAngle (d 1) (d 4) = θ 4 - θ 1 := by apply hA 0 1 <;> simp [α, β] <;> linarith
  have a27 : turnAngle (d 2) (d 7) = θ 7 - θ 2 := by apply hA 0 1 <;> simp [α, β] <;> linarith
  have b04 := hB (i := 0) (j := 4) (2 * t) (2 * s + 1) (by linarith) (by simp [α, β]; linarith)
    (by simp [α, β]; linarith) (by simp [α, β]; linarith)
  have b53 := hB (i := 5) (j := 3) 1 0 (by simp) (by simp [α, β]; linarith)
    (by simp [α, β]; linarith) (by simp [α, β]; linarith)
  have b34 := hB (i := 3) (j := 4) 0 1 (by simp) (by simp [α, β]; linarith)
    (by simp [α, β]; linarith) (by simp [α, β]; linarith)
  have b57 := hB (i := 5) (j := 7) (3 - 2 * t) (2 - 2 * s) (by linarith)
    (by simp [α, β]; linarith) (by simp [α, β]; linarith) (by simp [α, β]; linarith)
  -- the letters
  have c02 := crossDiff_inter_union h4 h4'
  have c42 := crossDiff_inter_union h4.symm ((Finset.union_comm _ _).trans h4')
  have c14 := crossDiff_inter_union h5 h5'
  have c13 := crossDiff_inter_union h5.symm ((Finset.union_comm _ _).trans h5')
  have c56 := crossDiff_inter_union h6 h6'
  have c36 := crossDiff_inter_union h6.symm ((Finset.union_comm _ _).trans h6')
  have c27 := crossDiff_inter_union h7 h7'
  have c25 := crossDiff_inter_union h7.symm ((Finset.union_comm _ _).trans h7')
  rw [Finset.inter_comm, Finset.union_comm (X _) (X _)] at c14 c13 c27 c25
  have he := two_mul_ladderExponent h4 h5 h6 h7 (h7'.trans h4'.symm) (h5' ▸ hcard)
  rw [h5'] at he
  rw [ladder_sum_follow, ladder_sum_merge, ladder_sum_split]
  simp only [turnAngle_neg_left, a02, a36, a56, a25, a42, a13, a14, a27, b04, b53, b34, b57,
    c02, c42, c14, c13, c56, c36, c27, c25]
  have w0 : letterWeight (X 0) + letterWeight (X 4) = letterWeight (X 7) + letterWeight (X 5) := by
    simp only [letterWeight, ← Finset.sum_union h4, ← Finset.sum_union h7, h4', h7']
  have w1 : letterWeight (X 1) = letterWeight (X 4) + letterWeight (X 3) := by
    rw [← h5', letterWeight, Finset.sum_union h5]
    rfl
  have w6 : letterWeight (X 6) = letterWeight (X 5) + letterWeight (X 3) := by
    rw [← h6', letterWeight, Finset.sum_union h6]
    rfl
  rw [w1, w6, eq_sub_of_add_eq w0]
  have he' := congrArg (Int.cast : ℤ → ℝ) he
  simp only [crossDiff] at he' ⊢
  push_cast at he' ⊢
  linear_combination Real.pi * he'

end GlFoam
