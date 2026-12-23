/-
The squares of the crossings as cycles of steps.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepSquare
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWeb

/-!
# The squares of the crossings

The step of a complex at a crossing is the membrane in the square of the ladder there.  It has the
colour matrix of a cycle step round that square.  On thinner webs on the same pieces the square is
the cycle of a step as well, and circles along it always have exits, since it has sides along
their pieces and sides against them.

* `GlFoam.IsSquareStep.exists_isCycleStep`: a square step is a cycle step.
* `GlFoam.DrawnDiagram.squareCycle`: the square of a crossing, in the sense of its step.
* `GlFoam.DrawnDiagram.hasExits_squareCycle`: it has exits on all webs on the pieces.
* `GlFoam.IsCycleStep.pieceWeb`: a step between resolutions carried to thinner webs.
* `GlFoam.DrawnDiagram.colourMatrix_stepFoam`: the matrix of a step is that of a cycle step.
-/

namespace GlFoam

/-- The segments of another quadrilateral step stay out of it, so it is a cycle step. -/
theorem IsSquareStep.exists_isCycleStep {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep Γ Γ' P) : ∃ left, IsCycleStep Γ Γ' 1 P left := by
  have hp := hs.isPolygonStep
  have out : ∀ (σ : ℝ) (j : Fin 4), 0 < σ * det2 (P (j + 1) - P j) (P (j - 1) - P j) →
      ∀ q, q ≠ P (j + 1) → q ≠ P (j - 1) → Γ.Joins (P j) q ∨ Γ'.Joins (P j) q →
        0 < σ * det2 (q - P j) (P (j + 1) - P j) ∨ 0 < σ * det2 (P (j - 1) - P j) (q - P j) := by
    intro σ j hab q h₁ h₂ hq
    by_contra hno
    simp only [not_or, not_lt] at hno
    obtain ⟨h₃, h₄⟩ := hno
    set a := P (j + 1) - P j
    set b := P (j - 1) - P j
    set v := q - P j
    have hne : det2 a b ≠ 0 := fun e => by rw [e, mul_zero] at hab; exact lt_irrefl _ hab
    refine hp.not_into (s := det2 v b / det2 a b) (t := det2 a v / det2 a b) (u := 0)
      ⟨j + 1, rfl⟩ ⟨j - 1, rfl⟩ hq ⟨h₁, h₂⟩ ?_ ?_ le_rfl ?_
    · rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul hab.ne'),
        show σ * det2 v b = -(σ * det2 b v) by simp [det2]; ring]
      exact div_nonneg (neg_nonneg.2 h₄) hab.le
    · rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul hab.ne'),
        show σ * det2 a v = -(σ * det2 v a) by simp [det2]; ring]
      exact div_nonneg (neg_nonneg.2 h₃) hab.le
    · show v = (det2 v b / det2 a b) • a + (det2 a v / det2 a b) • b + (0 : ℝ) • _
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        zero_mul, add_zero] <;>
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne] <;>
        simp only [det2] <;> ring
  have corner : ∀ j : Fin 4, det2 (P (j + 1) - P j) (P (j - 1) - P j) =
      det2 (P (j - 1 + 1) - P (j - 1)) (P (j - 1 + 2) - P (j - 1 + 1)) := fun j => by
    rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega]
    simp [det2]
    ring
  have meet := hp.meet
  rcases hs.convex with hc | hc
  · refine ⟨true, one_pos, by norm_num, hp.toFlowStep.injective, hp.step, meet,
      fun j q h₁ h₂ hq => ?_, hs.valence⟩
    have hab : 0 < det2 (P (j + 1) - P j) (P (j - 1) - P j) := by rw [corner]; exact hc _
    rw [if_pos rfl]
    rcases out 1 j (by rwa [one_mul]) q h₁ h₂ hq with h | h <;> rw [one_mul] at h
    exacts [Or.inr (Or.inr ⟨h, hab⟩), Or.inl ⟨hab, h⟩]
  · refine ⟨false, one_pos, by norm_num, hp.toFlowStep.injective, hp.step, meet,
      fun j q h₁ h₂ hq => ?_, hs.valence⟩
    have hab : det2 (P (j + 1) - P j) (P (j - 1) - P j) < 0 := by rw [corner]; exact hc _
    have hba : 0 < det2 (P (j - 1) - P j) (P (j + 1) - P j) := by
      rw [det2_swap]
      exact neg_pos.2 hab
    rw [if_neg Bool.false_ne_true]
    rcases out (-1) j (mul_pos_of_neg_of_neg (by norm_num) hab) q h₁ h₂ hq with h | h <;>
      rw [neg_one_mul, ← det2_swap] at h
    exacts [Or.inl ⟨hba, h⟩, Or.inr (Or.inr ⟨h, hba⟩)]

namespace DrawnDiagram

variable {D : DrawnDiagram} {r r' s s' : D.State} {g g' : D.Piece → ℕ}

open Classical in
/-- The square of a crossing, run as the step there adds flow. -/
noncomputable def squareCycle (D : DrawnDiagram) (c : Fin D.numCrossings) : Fin 4 → ℝ × ℝ :=
  if D.IsPositive c then ![D.node c 6, D.node c 7, D.node c 4, D.node c 5]
  else ![D.node c 5, D.node c 4, D.node c 7, D.node c 6]

/-- The corners of the square are the inner points of the ladder. -/
theorem exists_node_squareCycle (c : Fin D.numCrossings) (j : Fin 4) :
    ∃ i : Fin 8, 4 ≤ i ∧ D.squareCycle c j = D.node c i := by
  unfold squareCycle
  split_ifs <;> fin_cases j
  exacts [⟨6, by decide, rfl⟩, ⟨7, by decide, rfl⟩, ⟨4, by decide, rfl⟩, ⟨5, by decide, rfl⟩,
    ⟨5, by decide, rfl⟩, ⟨4, by decide, rfl⟩, ⟨7, by decide, rfl⟩, ⟨6, by decide, rfl⟩]

/-- A step is the membrane in the square. -/
theorem exists_isSquareStep_stepFoam {c : Fin D.numCrossings} (u : D.IsStepAt c r r') :
    ∃ hs : IsSquareStep (D.resolution r) (D.resolution r') (D.squareCycle c),
      D.stepFoam u = FoamBetween.membrane hs := by
  by_cases hp : D.IsPositive c
  · have e : D.squareCycle c = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5] := if_pos hp
    rw [e]
    exact ⟨_, dif_pos hp⟩
  · have e : D.squareCycle c = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] := if_neg hp
    rw [e]
    exact ⟨_, dif_neg hp⟩

/-- Flow runs forward along a piece. -/
theorem netFlow_pieceWeb_nonneg (hg : D.IsThinning r g) {x : D.Piece} (hx : D.IsValidPiece x) :
    0 ≤ (D.pieceWeb hg).netFlow (D.pieceTail x) (D.pieceHead x) := by
  classical
  rw [netFlow_pieceWeb]
  refine Finset.sum_nonneg fun y _ => ?_
  by_cases hy : g y = 0
  · simp [hy]
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  rw [sub_nonneg, if_neg (show ¬ (D.pieceTail y = D.pieceHead x ∧ D.pieceHead y = D.pieceTail x)
    from fun ⟨e₁, e₂⟩ => ?_)]
  · split_ifs <;> norm_num
  obtain rfl := D.piece_eq_of_ends (D.isValidPiece_of_present (mt (hg.vanish y) hy)) hx
    (by rw [e₁, e₂, Sym2.eq_swap])
  exact D.pieceTail_ne_pieceHead y e₁

/-- A cycle with a side along a piece and a side against one has exits on all webs on pieces. -/
theorem hasExits_pieceWeb {n : ℕ} [NeZero n] {P : Fin n → ℝ × ℝ} (hg : D.IsThinning r g)
    (hg' : D.IsThinning r' g') {i j : Fin n} {x y : D.Piece} (hx : D.IsValidPiece x)
    (hy : D.IsValidPiece y) (hi : D.pieceTail x = P i ∧ D.pieceHead x = P (i + 1))
    (hj : D.pieceTail y = P (j + 1) ∧ D.pieceHead y = P j) :
    HasExits (D.pieceWeb hg) (D.pieceWeb hg') P := by
  refine ⟨⟨j, ?_⟩, ⟨i, ?_⟩, ⟨i, Or.inl ?_⟩⟩
  · have h := netFlow_pieceWeb_nonneg hg hy
    rw [hj.1, hj.2] at h
    rw [show (D.pieceWeb hg).netFlow (P j) (P (j + 1)) =
      -(D.pieceWeb hg).netFlow (P (j + 1)) (P j) by simp [PlaneWeb.netFlow]]
    exact neg_nonpos.2 h
  · have h := netFlow_pieceWeb_nonneg hg' hx
    rwa [hi.1, hi.2] at h
  · have h := netFlow_pieceWeb_nonneg hg hx
    rwa [hi.1, hi.2] at h

/-- The square of a crossing has exits on all webs on the pieces. -/
theorem hasExits_squareCycle (c : Fin D.numCrossings) (hg : D.IsThinning r g)
    (hg' : D.IsThinning r' g') :
    HasExits (D.pieceWeb hg) (D.pieceWeb hg') (D.squareCycle c) := by
  have hv : ∀ l, D.IsValidPiece (.inr (c, l)) := fun l e h => nomatch h
  by_cases hp : D.IsPositive c
  · refine hasExits_pieceWeb hg hg' (i := 3) (j := 0) (hv 3) (hv 5) ?_ ?_ <;>
      simp [squareCycle, hp, pieceTail, pieceHead, ladderSource, ladderTarget]
  · refine hasExits_pieceWeb hg hg' (i := 0) (j := 3) (hv 4) (hv 3) ?_ ?_ <;>
      simp [squareCycle, hp, pieceTail, pieceHead, ladderSource, ladderTarget]

open Classical in
/-- The colour matrix of a step is that of any cycle step round its square. -/
theorem colourMatrix_stepFoam {N : ℕ} {c : Fin D.numCrossings} {left : Bool}
    (u : D.IsStepAt c r r')
    (h : IsCycleStep (D.resolution r) (D.resolution r') 1 (D.squareCycle c) left) :
    SlabFoam.colourMatrix N (D.stepFoam u).toSlab =
      SlabFoam.colourMatrix N (h.slab 1) := by
  obtain ⟨hs, e⟩ := exists_isSquareStep_stepFoam u
  rw [e]
  exact h.colourMatrix_membrane hs (fun _ _ => rfl)
    (hasExits_squareCycle c (D.isThinning_pieceThickness r) (D.isThinning_pieceThickness r'))

end DrawnDiagram

/-- **Steps on thinner webs.**  A cycle step between resolutions carries over to webs on their
pieces whose flows differ likewise. -/
theorem IsCycleStep.pieceWeb {D : DrawnDiagram} {r r' : D.State} {g g' : D.Piece → ℕ} {n m l : ℕ}
    [NeZero n] {P : Fin n → ℝ × ℝ} {left : Bool}
    (h : IsCycleStep (D.resolution r) (D.resolution r') m P left) (hl : 0 < l)
    (hg : D.IsThinning r g) (hg' : D.IsThinning r' g')
    (hflow : ∀ x, (m : ℤ) * ((g' x : ℤ) - g x) =
      l * ((D.pieceThickness r' x : ℤ) - D.pieceThickness r x)) :
    IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') l P left := by
  classical
  obtain ⟨j, -, hj⟩ := DrawnDiagram.exists_present_resolution hg
  obtain ⟨j', -, hj'⟩ := DrawnDiagram.exists_present_resolution hg'
  have up : ∀ x, ∃ y, unionTail (D.pieceWeb hg) (D.pieceWeb hg') x =
      unionTail (D.resolution r) (D.resolution r') y ∧
    unionHead (D.pieceWeb hg) (D.pieceWeb hg') x =
      unionHead (D.resolution r) (D.resolution r') y := by
    rintro (x | x)
    exacts [⟨.inl (j x), (hj x).1.symm, (hj x).2.symm⟩,
      ⟨.inr (j' x), (hj' x).1.symm, (hj' x).2.symm⟩]
  refine ⟨hl, h.three_le, h.injective, fun p q => ?_, fun x y => ?_,
    fun i q h₁ h₂ hq => h.outside i q h₁ h₂ ?_, DrawnDiagram.ncard_union_pieceWeb_le hg hg'⟩
  · have hm : (m : ℤ) ≠ 0 := by exact_mod_cast h.pos.ne'
    refine mul_left_cancel₀ hm ?_
    have e := h.step p q
    rw [D.netFlow_resolution, D.netFlow_resolution] at e
    rw [DrawnDiagram.netFlow_pieceWeb, DrawnDiagram.netFlow_pieceWeb, mul_add, ← sub_eq_iff_eq_add',
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib] at e
    rw [mul_left_comm, ← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← sub_mul, ← mul_sub, hflow x, mul_assoc]
  · obtain ⟨a, ha, ha'⟩ := up x
    obtain ⟨b, hb, hb'⟩ := up y
    rw [ha, ha', hb, hb']
    exact h.meet a b
  · rcases hq with ⟨⟨e, he⟩, hq⟩ | ⟨⟨e, he⟩, hq⟩
    · left
      refine (D.resolution r).joins_of_segment (j e) ?_
      rw [(hj e).1, (hj e).2]
      simp only [PlaneWeb.farEnd] at hq
      split_ifs at hq with ht
      · rw [ht, hq]
      · rw [hq, he.resolve_left ht, Sym2.eq_swap]
    · right
      refine (D.resolution r').joins_of_segment (j' e) ?_
      rw [(hj' e).1, (hj' e).2]
      simp only [PlaneWeb.farEnd] at hq
      split_ifs at hq with ht
      · rw [ht, hq]
      · rw [hq, he.resolve_left ht, Sym2.eq_swap]

end GlFoam
