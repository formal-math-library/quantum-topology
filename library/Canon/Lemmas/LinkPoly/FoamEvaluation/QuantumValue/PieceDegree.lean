/-
The degree of a colouring of a resolution in terms of the drawn diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.ColouringDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.CornerTurning
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.LadderTurning
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.PieceFlow

/-!
# The degree of a colouring of a resolution

The degree of a colouring of a resolution is a sum over the ends of the segments of the diagram, at
which it turns, and over its crossings.

## Main results

* `GlFoam.DrawnDiagram.colouringDegree_pieces`
-/

namespace GlFoam

open Complex in
/-- The angle of a direction in `[0, 2π)`. -/
noncomputable def fullAngle (u : ℝ × ℝ) : ℝ :=
  (equivRealProd.symm u).arg + if (equivRealProd.symm u).arg < 0 then 2 * Real.pi else 0

open Complex in
/-- The exterior angle between directions that are not opposite is the difference of their angles,
corrected by the passage of the angle `0`. -/
theorem turnAngle_eq_fullAngle {u v : ℝ × ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ t : ℝ, 0 < t → v ≠ -(t • u)) :
    turnAngle u v = fullAngle v - fullAngle u + 2 * Real.pi * passage u v := by
  have h0 : ∀ w : ℝ × ℝ, w ≠ 0 → equivRealProd.symm w ≠ 0 := fun w hw e =>
    hw (equivRealProd.symm.injective (e.trans (Complex.ext (by simp) (by simp))))
  refine arg_div_eq (h0 u hu) (h0 v hv) fun t ht e => h t ht ?_
  refine equivRealProd.symm.injective (e.trans ?_)
  refine Complex.ext ?_ ?_ <;> simp

variable {N : ℕ}

/-- The weights of disjoint sets add up. -/
theorem letterWeight_union {X Y : Finset (Fin N)} (h : Disjoint X Y) :
    letterWeight (X ∪ Y) = letterWeight X + letterWeight Y :=
  Finset.sum_union h

namespace DrawnDiagram

variable {D : DrawnDiagram} {r : D.State} {X : D.Piece → Finset (Fin N)}

/-- Two sums over the pieces at the ends of a segment, by crossings. -/
theorem sum_endPiece_sub (g : Fin D.numEdges → D.Piece → ℝ) :
    (∑ e, g e (D.endPiece false e)) - ∑ e, g e (D.endPiece true e) =
      ∑ c, (g (D.leftStrand c) (.inr (c, 0)) + g (D.rightStrand c) (.inr (c, 1)) -
        g (D.leftStrand c) (.inr (c, 6)) - g (D.rightStrand c) (.inr (c, 7))) := by
  classical
  rw [← Finset.sum_sub_distrib, D.sum_plain_add_strands, Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [endPiece_leftStrand, endPiece_rightStrand, if_true, if_false, Bool.false_eq_true]
    ring
  · intro e _
    split_ifs with he
    · rw [he.endPiece, he.endPiece, sub_self]
    · rfl

/-- A sum over pairs of segments of a resolution as one over pairs of pieces. -/
theorem sum_sum_segments {G : D.Piece → D.Piece → ℝ}
    (hG : ∀ x, D.pieceThickness r x = 0 → ∀ y, G x y = 0 ∧ G y x = 0) :
    (∑ e : Fin (D.resolution r).numEdges, ∑ e' : Fin (D.resolution r).numEdges,
      G (D.pieceAt r e) (D.pieceAt r e')) = ∑ x, ∑ y, G x y := by
  rw [← D.sum_segments (r := r) (fun x => ∑ y, G x y) fun x hx =>
    Finset.sum_eq_zero fun y _ => (hG x hx y).1]
  exact Finset.sum_congr rfl fun e _ => D.sum_segments (r := r) (G (D.pieceAt r e)) fun y hy =>
    (hG y hy _).2

/-- **The degree of a colouring of a resolution** in terms of the diagram: the letters of a strand
count where it turns through the angle `0`, and at a crossing the letters that change the strand
count if the angle `0` lies between the strands. -/
theorem colouringDegree_pieces (hX : ∀ x, (X x).card = D.pieceThickness r x)
    (hflow : D.IsPieceFlow X) :
    (D.resolution r).colouringDegree (fun e => X (D.pieceAt r e)) =
      (∑ e, letterWeight (X (D.endPiece true e)) * passage (D.dir e) (D.dir (D.succEdge e))) +
        ∑ c, ((letterWeight (X (.inr (c, 0))) - letterWeight (X (.inr (c, 6)))) *
            passage (D.dir (D.leftStrand c)) (D.dir (D.rightStrand c)) -
          ladderExponent (X (.inr (c, 0))) (X (.inr (c, 1))) (X (.inr (c, 7)))
            (X (.inr (c, 4)))) := by
  classical
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine Int.cast_injective (α := ℝ) (mul_left_cancel₀ h2π ?_)
  have h0 : ∀ x, D.pieceThickness r x = 0 → X x = ∅ := fun x hx =>
    Finset.card_eq_zero.1 ((hX x).trans hx)
  have hplain : ∀ e, ¬ D.IsPlain e → X (.inl e) = ∅ := fun e he => h0 _ (by
    rw [pieceThickness_inl, if_neg he])
  -- the sums over pieces
  have s1 := (D.sum_head_tail (F := fun x y => (crossDiff (X x ∩ X y) (X x ∪ X y)ᶜ : ℝ) *
    turnAngle (D.pieceDir x) (D.pieceDir y)) fun e he x => by simp [hplain e he, crossDiff])
  have s2 := (D.sum_head_head (F := fun x y => (QuantumGroup.ExteriorWebs.cross (X x) (X y) : ℝ) *
    turnAngle (D.pieceDir x) (-D.pieceDir y)) fun e he x => by simp [hplain e he])
  have s3 := (D.sum_tail_tail (F := fun x y => (QuantumGroup.ExteriorWebs.cross (X y) (X x) : ℝ) *
    turnAngle (-D.pieceDir x) (D.pieceDir y)) fun e he x => by simp [hplain e he])
  rw [← sum_sum_segments (r := r) fun x hx y => by simp [h0 x hx, crossDiff]] at s1
  rw [← sum_sum_segments (r := r) fun x hx y => by simp [h0 x hx]] at s2 s3
  have hinj := D.pieceAt_injective r
  have w := PlaneWeb.two_pi_mul_colouringDegree ((isColouring_iff_isPieceFlow hX).2 hflow)
  have hite : ∀ (f : D.Piece → ℝ × ℝ) (G : D.Piece → D.Piece → ℝ)
      (e e' : Fin (D.resolution r).numEdges),
      (if e ≠ e' ∧ f (D.pieceAt r e) = f (D.pieceAt r e') then
        G (D.pieceAt r e) (D.pieceAt r e') else 0) =
      if D.pieceAt r e ≠ D.pieceAt r e' ∧ f (D.pieceAt r e) = f (D.pieceAt r e') then
        G (D.pieceAt r e) (D.pieceAt r e') else 0 := fun f G e e' => by
    by_cases h : e = e'
    · rw [if_neg fun hh => hh.1 h, if_neg fun hh => hh.1 (congrArg _ h)]
    · by_cases hP : f (D.pieceAt r e) = f (D.pieceAt r e')
      · rw [if_pos ⟨h, hP⟩, if_pos ⟨fun hh => h (hinj hh), hP⟩]
      · rw [if_neg fun hh => hP hh.2, if_neg fun hh => hP hh.2]
  have t2 := (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ =>
    hite D.pieceHead (fun x y => (QuantumGroup.ExteriorWebs.cross (X x) (X y) : ℝ) *
        turnAngle (D.pieceDir x) (-D.pieceDir y)) e e').trans s2
  have t3 := (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ =>
    hite D.pieceTail (fun x y => (QuantumGroup.ExteriorWebs.cross (X y) (X x) : ℝ) *
        turnAngle (-D.pieceDir x) (D.pieceDir y)) e e').trans s3
  have hsum := w.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) s1 t2) t3)
  -- the ladders
  have hlad := fun c => ladder_turning (D.planeCross_strands_pos c) (D.strands_cross c).2
    (X := fun i => X (.inr (c, i))) (hflow.node_four c).1 (hflow.node_four c).2
    (hflow.node_five c).1 (hflow.node_five c).2 (hflow.node_six c).1 (hflow.node_six c).2
    (hflow.node_seven c).1 (hflow.node_seven c).2
    ((hX (.inr (c, 7))).trans (hX (.inr (c, 1))).symm) rfl
  rw [hsum, add_assoc, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine (congrArg (_ + ·) (Finset.sum_congr rfl fun c _ =>
    (add_assoc _ _ _).symm.trans (hlad c))).trans ?_
  -- the ends of the segments
  have hend : ∀ e, (crossDiff (X (D.endPiece true e) ∩ X (D.endPiece false (D.succEdge e)))
        (X (D.endPiece true e) ∪ X (D.endPiece false (D.succEdge e)))ᶜ : ℝ) *
        turnAngle (D.pieceDir (D.endPiece true e)) (D.pieceDir (D.endPiece false (D.succEdge e))) =
      2 * Real.pi *
          (letterWeight (X (D.endPiece true e)) * passage (D.dir e) (D.dir (D.succEdge e))) +
        letterWeight (X (D.endPiece false (D.succEdge e))) * (fullAngle (D.dir (D.succEdge e)) +
          turnAngle (D.dir (D.succEdge e)) (D.pieceDir (D.endPiece false (D.succEdge e)))) -
        letterWeight (X (D.endPiece true e)) * (fullAngle (D.dir e) +
          turnAngle (D.dir e) (D.pieceDir (D.endPiece true e))) := by
    intro e
    rw [hflow.follow, Finset.inter_self, Finset.union_self, crossDiff_compl, turnAngle_endPiece,
      turnAngle_eq_fullAngle (D.dir_ne_zero _) (D.dir_ne_zero _) fun t ht =>
        D.ne_neg_smul_of_mem_segment e (left_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) ht.le]
    ring
  have hshift := D.succEdge.bijective.sum_comp fun e =>
    (letterWeight (X (D.endPiece false e)) : ℝ) * (fullAngle (D.dir e) +
      turnAngle (D.dir e) (D.pieceDir (D.endPiece false e)))
  have hsub := D.sum_endPiece_sub fun e x => (letterWeight (X x) : ℝ) * (fullAngle (D.dir e) +
      turnAngle (D.dir e) (D.pieceDir x))
  rw [Finset.sum_congr rfl fun e _ => hend e, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hshift, add_sub_assoc, hsub, add_assoc, ← Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast
  rw [mul_add, Finset.mul_sum _ _ (2 * Real.pi)]
  refine congrArg₂ (· + ·) rfl ((Finset.sum_congr rfl fun c _ => ?_).trans
    (Finset.mul_sum _ _ (2 * Real.pi)).symm)
  -- one crossing
  have hlr := D.planeCross_strands_pos c
  have hl := fun b => (D.planeCross_pieceDir_pos b c).1
  have hr := fun b => (D.planeCross_pieceDir_pos b c).2
  simp only [endPiece_leftStrand, endPiece_rightStrand] at hl hr
  have hl0 := hl false
  have hl6 := hl true
  have hr1 := hr false
  have hr7 := hr true
  simp only [if_true, if_false, Bool.false_eq_true, planeCross] at hl0 hl6 hr1 hr7 hlr
  set l := D.dir (D.leftStrand c) with hldef
  set ρ := D.dir (D.rightStrand c) with hrdef
  have e0 : turnAngle l (D.pieceDir (.inr (c, 0))) =
      turnAngle (l + ρ) (D.pieceDir (.inr (c, 0))) - turnAngle (l + ρ) l :=
    turnAngle_eq_sub (a := ρ.2) (b := -ρ.1) (by simp; linarith) (by linarith) (by linarith)
  have e6 : turnAngle l (D.pieceDir (.inr (c, 6))) =
      turnAngle (l + ρ) (D.pieceDir (.inr (c, 6))) - turnAngle (l + ρ) l :=
    turnAngle_eq_sub (a := ρ.2) (b := -ρ.1) (by simp; linarith) (by linarith) (by linarith)
  have e1 : turnAngle ρ (D.pieceDir (.inr (c, 1))) =
      turnAngle (l + ρ) (D.pieceDir (.inr (c, 1))) - turnAngle (l + ρ) ρ :=
    turnAngle_eq_sub (a := -l.2) (b := l.1) (by simp; linarith) (by linarith) (by linarith)
  have e7 : turnAngle ρ (D.pieceDir (.inr (c, 7))) =
      turnAngle (l + ρ) (D.pieceDir (.inr (c, 7))) - turnAngle (l + ρ) ρ :=
    turnAngle_eq_sub (a := -l.2) (b := l.1) (by simp; linarith) (by linarith) (by linarith)
  have em : turnAngle l ρ = turnAngle (l + ρ) ρ - turnAngle (l + ρ) l :=
    turnAngle_eq_sub (a := ρ.2 - l.2) (b := l.1 - ρ.1) (by simp; linarith) (by linarith)
      (by linarith)
  have ef : turnAngle l ρ = fullAngle ρ - fullAngle l + 2 * Real.pi * passage l ρ :=
    turnAngle_eq_fullAngle (D.dir_ne_zero _) (D.dir_ne_zero _) fun t _ h => by
      rw [h] at hlr
      simp at hlr
      linarith
  have hκ : (letterWeight (X (.inr (c, 0))) + letterWeight (X (.inr (c, 1))) : ℝ) =
      letterWeight (X (.inr (c, 7))) + letterWeight (X (.inr (c, 6))) := by
    rw [← (hflow.node_five c).2, ← (hflow.node_six c).2, letterWeight_union (hflow.node_five c).1,
      letterWeight_union (hflow.node_six c).1]
    have h2 := congrArg letterWeight ((hflow.node_four c).2.trans (hflow.node_seven c).2.symm)
    rw [letterWeight_union (hflow.node_four c).1, letterWeight_union (hflow.node_seven c).1] at h2
    have h3 := congrArg (Int.cast (R := ℝ)) h2
    push_cast at h3 ⊢
    linarith
  change (letterWeight (X (.inr (c, 0))) : ℝ) *
        (fullAngle l + turnAngle l (D.pieceDir (.inr (c, 0)))) +
      letterWeight (X (.inr (c, 1))) * (fullAngle ρ + turnAngle ρ (D.pieceDir (.inr (c, 1)))) -
      letterWeight (X (.inr (c, 6))) * (fullAngle l + turnAngle l (D.pieceDir (.inr (c, 6)))) -
      letterWeight (X (.inr (c, 7))) * (fullAngle ρ + turnAngle ρ (D.pieceDir (.inr (c, 7)))) +
      (letterWeight (X (.inr (c, 6))) * turnAngle (l + ρ) (D.pieceDir (.inr (c, 6))) +
        letterWeight (X (.inr (c, 7))) * turnAngle (l + ρ) (D.pieceDir (.inr (c, 7))) -
        letterWeight (X (.inr (c, 0))) * turnAngle (l + ρ) (D.pieceDir (.inr (c, 0))) -
        letterWeight (X (.inr (c, 1))) * turnAngle (l + ρ) (D.pieceDir (.inr (c, 1))) -
        2 * Real.pi * ladderExponent _ _ _ _) = _
  rw [e0, e1, e6, e7]
  linear_combination (fullAngle ρ - turnAngle (l + ρ) ρ) * hκ +
    (letterWeight (X (.inr (c, 0))) - letterWeight (X (.inr (c, 6))) : ℝ) * (ef - em)

end DrawnDiagram

end GlFoam
