/-
The matrices of the round trips at a parallel bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepFar
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelPaths

/-!
# Round trips at a parallel bigon

From the resolution with both thick webs the bigon collapses and opens again; this pinch has degree
minus two, and its matrix relates the colourings that agree outside.  Up from a smoothed crossing,
through the pinch and down again is then diagonal, and being integral of degree zero it squares to
one.

* `GlFoam.DrawnDiagram.IsParallelBigon.pinch`: the pinch.
* `GlFoam.DrawnDiagram.IsParallelBigon.isPathMatrix_pinch`: its matrix.
* `GlFoam.DrawnDiagram.IsParallelBigon.hasWeightDegree_pinch`: its degree.
* `GlFoam.DrawnDiagram.IsParallelBigon.roundTrip_sq`: the round trips.
* `GlFoam.DrawnDiagram.IsParallelBigon.crossing_eq_zero`: from one smoothed crossing to the other
  there and back through the pinch nothing is left.
* `GlFoam.DrawnDiagram.IsParallelBigon.eq_zero_of_vecMul`: the two steps down tell the vectors
  apart.
-/

namespace GlFoam

open FoamBetween

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {A B c : Fin D.numCrossings} {r r' : D.State}
  {P Q : Fin 4 → ℝ × ℝ}

/-- The colourings of a resolution can be filled. -/
theorem isFillable_resolution (r : D.State) (γ : Fin (D.resolution r).numEdges → Finset (Fin N))
    (hγ : (D.resolution r).IsColouring γ) : FoamBetween.IsFillable γ :=
  (D.isThinning_pieceThickness r).isFillable γ hγ

/-- The membrane in the ladder of a crossing has weight degree one. -/
theorem hasWeightDegree_membrane (hs : IsSquareStep (D.resolution r) (D.resolution r') P)
    (hP : P = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
      P = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5])
    (hc : (r' c : ℕ) = r c + 1 ∨ (r c : ℕ) = r' c + 1) :
    SlabFoam.HasWeightDegree N (FoamBetween.membrane hs).toSlab 1 := fun y => by
  refine ⟨0, ?_, ?_⟩
  · erw [numerator_membrane hs y]
    exact MvPolynomial.isHomogeneous_one _ _
  have hb := (D.isThinning_pieceThickness r).isFillable _
    ((FoamBetween.membrane hs).isColouring_bottomPigments y)
  have ht := (D.isThinning_pieceThickness r').isFillable _
    ((FoamBetween.membrane hs).isColouring_topPigments y)
  have := D.degree_membrane_resolution hs hP hc y hb ht
  rw [degree_membrane hs N] at this
  erw [FoamBetween.sum_eulerChar_bichrome_of_fillable (FoamBetween.membrane hs) y hb ht]
  rw [Nat.cast_zero, mul_zero, zero_sub, neg_neg]
  exact this

namespace IsParallelBigon

variable (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1) (hA : (r A : ℕ) = 1)
  (hB : (r B : ℕ) = 1)

/-- The cycle step down and back. -/
noncomputable def pinch : SlabFoam (D.resolution r) (D.resolution r) :=
  ((h.isCycleStep hD hA hB).slab 1).stack ((h.isCycleStep hD hA hB).symm.slab 1)

/-- The matrix of the pinch is the product of those of its two steps. -/
theorem colourMatrix_pinch : SlabFoam.colourMatrix N (h.pinch hD hA hB) =
    SlabFoam.colourMatrix N ((h.isCycleStep hD hA hB).slab 1) *
      SlabFoam.colourMatrix N ((h.isCycleStep hD hA hB).symm.slab 1) :=
  SlabFoam.colourMatrix_stack _ _ (h.isThinning_collapsed hD hA hB).isFillable

/-- **The pinch** relates the colourings that agree outside. -/
theorem isPathMatrix_pinch :
    IsPathMatrix (N := N) (D.isThinning_pieceThickness r) (D.isThinning_pieceThickness r)
      (fun κ κ' => Set.EqOn κ κ' (D.bigonLocal A B)ᶜ)
      (SlabFoam.colourMatrix N (h.pinch hD hA hB)) := by
  erw [h.colourMatrix_pinch hD hA hB]
  have hr := D.isThinning_pieceThickness r
  have hT := h.isThinning_collapsed hD hA hB
  have down := (isPieceStep_slab (N := N) hr hT (h.isCycleStep hD hA hB)).isPathMatrix.congr
    (R' := fun κ κ' => Set.EqOn κ κ' (D.bigonLocal A B)ᶜ)
    fun κ κ' hκ hκ' => h.change_iff_collapse hD hA hB hκ hκ'
  have up := (isPieceStep_slab (N := N) hT hr (h.isCycleStep hD hA hB).symm).isPathMatrix.congr
    (R' := fun κ κ' => Set.EqOn κ κ' (D.bigonLocal A B)ᶜ)
    fun κ κ' hκ hκ' =>
      ⟨fun ⟨a, hs⟩ => ((h.change_iff_collapse hD hA hB hκ' hκ).1 ⟨a, hs.symm⟩).symm, fun he =>
        ((h.change_iff_collapse hD hA hB hκ' hκ).2 he.symm).imp fun _ hs => hs.symm⟩
  refine down.mul up (fun κ κ'' hκ _ => ⟨fun he => ?_, fun ⟨κ', _, e₁, e₂⟩ => e₁.trans e₂⟩)
    fun κ κ₁ κ₂ κ'' _ h₁ h₂ _ e₁ _ e₂ _ => h.eq_of_collapsed hD hA hB h₁ h₂ (e₁.symm.trans e₂)
  obtain ⟨a, κ', -, hκ', hs⟩ := h.exists_collapse hD hA hB hκ
  have e := (h.change_iff_collapse hD hA hB hκ hκ').1 ⟨a, hs⟩
  exact ⟨κ', hκ', e, e.symm.trans he⟩

open Classical in
/-- The flows along the cycle before and after the step. -/
theorem netFlow_cycle (j : Fin (D.bigonSize A)) :
    (D.resolution r).netFlow (D.bigonCycle A B j) (D.bigonCycle A B (j + 1)) =
        D.bigonTurnSign A j ∧
      (D.pieceWeb (h.isThinning_collapsed hD hA hB)).netFlow (D.bigonCycle A B j)
        (D.bigonCycle A B (j + 1)) = D.bigonTurnSign A j + 1 := by
  suffices e : (D.resolution r).netFlow (D.bigonCycle A B j) (D.bigonCycle A B (j + 1)) =
      D.bigonTurnSign A j by
    refine ⟨e, ?_⟩
    rw [(h.isCycleStep hD hA hB).netFlow_eq, e,
      polygonTurns_side (bigonCycle_injective A B) (h.isCycleStep hD hA hB).three_le]
    simp
  have ht := h.thickness_bigonPiece hD hA hB j
  have hv : D.IsValidPiece (D.bigonPiece A B j) :=
    D.isValidPiece_of_present (r := r) (by omega)
  have key := D.sum_pieceSign (f := fun x => (D.pieceThickness r x : ℤ))
    (fun y hy => by simp [D.pieceThickness_of_not_valid hy]) hv
  rw [← D.pieceWeb_pieceThickness r, netFlow_pieceWeb]
  have e := h.ends j
  unfold bigonTurnSign
  split_ifs at e ⊢
  · rw [← e.1, ← e.2]
    exact key.trans (by rw [ht, Nat.cast_one])
  · rw [← e.1, ← e.2]
    refine Eq.trans ?_ (congrArg Neg.neg (key.trans (by rw [ht, Nat.cast_one])))
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_neg, pieceSign, neg_sub]

open Classical in
/-- The sign changes at two corners of the cycle. -/
theorem sum_turnSign_change (w : ℤ) :
    ∑ j : Fin (D.bigonSize A),
      (if D.bigonTurnSign A (j - 1 : Fin (D.bigonSize A)).val = D.bigonTurnSign A j.val then 0
        else w) = 2 * w := by
  have hlt : D.arcLength (A, false) + 2 < D.bigonSize A := by simp only [bigonSize]; omega
  have key : ∀ j : Fin (D.bigonSize A),
      D.bigonTurnSign A (j - 1 : Fin (D.bigonSize A)).val = D.bigonTurnSign A j.val ↔
        j ≠ 0 ∧ j ≠ ⟨_, hlt⟩ := fun j => by
    by_cases hj : j = 0
    · subst hj
      simp only [ne_eq, not_true, false_and, iff_false, bigonTurnSign]
      rw [if_neg, if_pos] <;> simp [bigonSize]
      omega
    · have h0 : j.val ≠ 0 := fun e => hj (Fin.ext e)
      rw [val_pred_bigon (by omega)]
      simp only [ne_eq, hj, not_false_eq_true, true_and, Fin.ext_iff, bigonTurnSign]
      split_ifs <;> simp <;> omega
  have hne : (0 : Fin (D.bigonSize A)) ≠ ⟨_, hlt⟩ := fun e => by simp [Fin.ext_iff] at e
  simp only [key]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    show (Finset.univ.filter fun j : Fin (D.bigonSize A) => ¬ (j ≠ 0 ∧ j ≠ ⟨_, hlt⟩)) =
      {0, ⟨_, hlt⟩} by ext j; simp; tauto,
    Finset.card_pair hne]
  simp

/-- **The pinch has degree minus two.** -/
theorem hasWeightDegree_pinch : SlabFoam.HasWeightDegree N (h.pinch hD hA hB) (-2) := by
  have H := h.isCycleStep hD hA hB
  have down : SlabFoam.HasWeightDegree N (H.slab 1) (-1) := by
    refine H.hasWeightDegree 1 (MvPolynomial.isHomogeneous_one _ _) ?_
    have e : ∀ k, legWeight N 1
        ((D.resolution r).netFlow (D.bigonCycle A B (k - 1)) (D.bigonCycle A B k))
        ((D.resolution r).netFlow (D.bigonCycle A B k) (D.bigonCycle A B (k + 1))) =
        if D.bigonTurnSign A (k - 1 : Fin (D.bigonSize A)).val = D.bigonTurnSign A k.val then 0
          else (N : ℤ) - 2 := fun k => by
      have e₀ := (h.netFlow_cycle hD hA hB (k - 1)).1
      rw [sub_add_cancel] at e₀
      rw [e₀, (h.netFlow_cycle hD hA hB k).1]
      unfold bigonTurnSign legWeight
      split_ifs <;> simp_all <;> ring
    simp only [e, sum_turnSign_change]
    push_cast
    ring
  have up : SlabFoam.HasWeightDegree N (H.symm.slab 1) (-1) := by
    refine H.symm.hasWeightDegree 1 (MvPolynomial.isHomogeneous_one _ _) ?_
    have swap : ∀ p q, (D.pieceWeb (h.isThinning_collapsed hD hA hB)).netFlow q p =
        -(D.pieceWeb (h.isThinning_collapsed hD hA hB)).netFlow p q := fun p q => by
      simp [PlaneWeb.netFlow]
    have e : ∀ j : Fin (D.bigonSize A), legWeight N 1
        ((D.pieceWeb (h.isThinning_collapsed hD hA hB)).netFlow
          (D.bigonCycle A B (j.rev - 1).rev) (D.bigonCycle A B j.rev.rev))
        ((D.pieceWeb (h.isThinning_collapsed hD hA hB)).netFlow
          (D.bigonCycle A B j.rev.rev) (D.bigonCycle A B (j.rev + 1).rev)) =
        if D.bigonTurnSign A (j - 1 : Fin (D.bigonSize A)).val = D.bigonTurnSign A j.val then 0
          else (N : ℤ) - 2 := fun j => by
      have e₀ := (h.netFlow_cycle hD hA hB (j - 1)).2
      rw [sub_add_cancel] at e₀
      rw [show (j.rev - 1).rev = j + 1 by rw [Fin.rev_sub, Fin.rev_rev],
        show (j.rev + 1).rev = j - 1 by rw [Fin.rev_add, Fin.rev_rev], Fin.rev_rev,
        swap _ (D.bigonCycle A B (j + 1)), swap (D.bigonCycle A B (j - 1)), e₀,
        (h.netFlow_cycle hD hA hB j).2]
      clear e₀ swap
      unfold bigonTurnSign legWeight
      split_ifs <;> simp_all <;> ring
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Function.comp_apply]
    rw [Finset.sum_congr rfl fun j _ => e j, sum_turnSign_change]
    push_cast
    ring
  simpa [pinch] using down.stack up

section Step

variable (hcc : c = A ∨ c = B) (hne : ∀ d, d ≠ c → r' d = r d) (hc : (r' c : ℕ) = 0)
include h hD hA hB hcc hne hc

/-- The step down at a crossing. -/
theorem isPathMatrix_down (hs : IsSquareStep (D.resolution r) (D.resolution r') P) :
    IsPathMatrix (N := N) (D.isThinning_pieceThickness r) (D.isThinning_pieceThickness r')
      (fun κ κ' => Set.EqOn κ κ' (D.bigonLocal A B)ᶜ ∧ D.IsStraightAt c κ)
      (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab) := by
  have hc1 : (r c : ℕ) = 1 := by rcases hcc with rfl | rfl <;> assumption
  exact (isPieceStep_membrane hs (x := .inr (c, 4))
    (by simp [pieceThickness_crossing hD hc1, pieceThickness_smooth hD hc])).isPathMatrix.congr
      fun κ κ' hκ hκ' => h.change_iff_straight hD hA hB hcc hne hc hκ hκ'

/-- The step up at a crossing. -/
theorem isPathMatrix_up (hs : IsSquareStep (D.resolution r') (D.resolution r) P) :
    IsPathMatrix (N := N) (D.isThinning_pieceThickness r') (D.isThinning_pieceThickness r)
      (fun κ κ' => Set.EqOn κ' κ (D.bigonLocal A B)ᶜ ∧ D.IsStraightAt c κ')
      (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab) := by
  have hc1 : (r c : ℕ) = 1 := by rcases hcc with rfl | rfl <;> assumption
  exact (isPieceStep_membrane hs (x := .inr (c, 4))
    (by simp [pieceThickness_crossing hD hc1, pieceThickness_smooth hD hc])).isPathMatrix.congr
      fun κ κ' hκ hκ' =>
        ⟨fun ⟨a, ha⟩ => (h.change_iff_straight hD hA hB hcc hne hc hκ' hκ).1 ⟨a, ha.symm⟩,
          fun he => ((h.change_iff_straight hD hA hB hcc hne hc hκ' hκ).2 he).imp fun _ ha => ha.symm⟩

/-- The pinch and the step down. -/
theorem isPathMatrix_pinch_down (hs : IsSquareStep (D.resolution r) (D.resolution r') P) :
    IsPathMatrix (N := N) (D.isThinning_pieceThickness r) (D.isThinning_pieceThickness r')
      (fun κ κ' => Set.EqOn κ κ' (D.bigonLocal A B)ᶜ)
      (SlabFoam.colourMatrix N (h.pinch hD hA hB) *
        SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab) := by
  refine (h.isPathMatrix_pinch hD hA hB).mul (h.isPathMatrix_down hD hA hB hcc hne hc hs)
    (fun κ κ'' hκ _ => ⟨fun he => ?_, fun ⟨κ', _, e₁, e₂, _⟩ => e₁.trans e₂⟩)
    fun κ κ₁ κ₂ κ'' _ h₁ h₂ _ e₁ s₁ e₂ s₂ =>
      h.eq_of_straight hD hA hB hcc h₁ h₂ (fun x hx => (e₁.symm.trans e₂) hx)
        (iff_of_true s₁.2 s₂.2)
  obtain ⟨κ', hκ', e, s⟩ := h.exists_straight hD hA hB hcc hκ
  exact ⟨κ', hκ', fun x hx => e x hx, (Set.EqOn.symm fun x hx => e x hx).trans he, s⟩

/-- The step up and the pinch. -/
theorem isPathMatrix_up_pinch (hs : IsSquareStep (D.resolution r') (D.resolution r) P) :
    IsPathMatrix (N := N) (D.isThinning_pieceThickness r') (D.isThinning_pieceThickness r)
      (fun κ κ' => Set.EqOn κ κ' (D.bigonLocal A B)ᶜ)
      (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab *
        SlabFoam.colourMatrix N (h.pinch hD hA hB)) := by
  refine (h.isPathMatrix_up hD hA hB hcc hne hc hs).mul (h.isPathMatrix_pinch hD hA hB)
    (fun κ κ'' _ hκ'' => ⟨fun he => ?_, fun ⟨κ', _, ⟨e₁, _⟩, e₂⟩ => e₁.symm.trans e₂⟩)
    fun κ κ₁ κ₂ κ'' _ h₁ h₂ _ e₁ _ e₂ _ =>
      h.eq_of_straight hD hA hB hcc h₁ h₂ (fun x hx => (e₁.1.trans e₂.1.symm) hx)
        (iff_of_true e₁.2 e₂.2)
  obtain ⟨κ', hκ', e, s⟩ := h.exists_straight hD hA hB hcc hκ''
  exact ⟨κ', hκ', ⟨(Set.EqOn.symm fun x hx => e x hx).trans he.symm, s⟩,
    Set.EqOn.symm fun x hx => e x hx⟩

open Classical in
/-- **The round trips** at a smoothed crossing square to one. -/
theorem roundTrip_sq (hup : IsSquareStep (D.resolution r') (D.resolution r) P)
    (hdown : IsSquareStep (D.resolution r) (D.resolution r') Q)
    (hP : P = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
      P = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5])
    (hQ : Q = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
      Q = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5])
    (hspl : HasIntegralSplitting N (D.resolution r')) :
    colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hup).toSlab *
        (SlabFoam.colourMatrix N (h.pinch hD hA hB) *
          SlabFoam.colourMatrix N (FoamBetween.membrane hdown).toSlab)) *
      colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane hup).toSlab *
        (SlabFoam.colourMatrix N (h.pinch hD hA hB) *
          SlabFoam.colourMatrix N (FoamBetween.membrane hdown).toSlab)) = 1 := by
  have hr := D.isThinning_pieceThickness r
  have hr' := D.isThinning_pieceThickness r'
  have hc1 : (r c : ℕ) = 1 := by rcases hcc with rfl | rfl <;> assumption
  refine IsPathMatrix.colourBlock_sq (hg := hr') ((h.isPathMatrix_up hD hA hB hcc hne hc hup).mul
    (h.isPathMatrix_pinch_down hD hA hB hcc hne hc hdown) (fun κ κ'' hκ hκ'' => ⟨fun he => ?_,
      fun ⟨κ', _, ⟨e₁, _⟩, e₂⟩ =>
        h.eq_of_smooth hD hA hB hcc hne hc hκ hκ'' (e₁.symm.trans e₂)⟩)
    fun κ κ₁ κ₂ κ'' _ h₁ h₂ _ e₁ _ e₂ _ =>
      h.eq_of_straight hD hA hB hcc h₁ h₂ (fun x hx => (e₁.1.trans e₂.1.symm) hx)
        (iff_of_true e₁.2 e₂.2)) hspl ?_
  · obtain ⟨κ', hκ', e, s⟩ := h.exists_above hD hA hB hcc hne hc hκ
    exact ⟨κ', hκ', ⟨e, s⟩, he ▸ e⟩
  · have hdeg := (hasWeightDegree_membrane (N := N) hup hP (Or.inl (by omega))).stack
      ((h.hasWeightDegree_pinch (N := N) hD hA hB).stack
        (hasWeightDegree_membrane (N := N) hdown hQ (Or.inr (by omega))))
    norm_num at hdeg
    have := SlabFoam.pairsInDegree_colourBlock hdeg hr'.isFillable hr'.isFillable
    rw [SlabFoam.colourMatrix_stack _ _ (isFillable_resolution r),
      SlabFoam.colourMatrix_stack _ _ (isFillable_resolution r)] at this
    exact this

end Step

variable {c' : Fin D.numCrossings} {r'' : D.State} (hcc : c = A ∨ c = B) (hcc' : c' = A ∨ c' = B)
  (hne : ∀ d, d ≠ c → r' d = r d) (hc : (r' c : ℕ) = 0)
  (hne' : ∀ d, d ≠ c' → r'' d = r d) (hc' : (r'' c' : ℕ) = 0)
include h hD hA hB hcc hcc' hne hc hne' hc'

open Classical in
/-- **From one smoothed crossing to the other** up, twice through the pinch and down is zero: back
again it would be diagonal of negative degree. -/
theorem crossing_eq_zero {P' Q' : Fin 4 → ℝ × ℝ}
    (hup : IsSquareStep (D.resolution r') (D.resolution r) P)
    (hdown : IsSquareStep (D.resolution r) (D.resolution r'') Q')
    (hup' : IsSquareStep (D.resolution r'') (D.resolution r) P')
    (hdown' : IsSquareStep (D.resolution r) (D.resolution r') Q)
    (hP : P = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
      P = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5])
    (hQ : Q = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
      Q = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5])
    (hP' : P' = ![D.node c' 5, D.node c' 4, D.node c' 7, D.node c' 6] ∨
      P' = ![D.node c' 6, D.node c' 7, D.node c' 4, D.node c' 5])
    (hQ' : Q' = ![D.node c' 5, D.node c' 4, D.node c' 7, D.node c' 6] ∨
      Q' = ![D.node c' 6, D.node c' 7, D.node c' 4, D.node c' 5])
    (hspl : HasIntegralSplitting N (D.resolution r')) :
    SlabFoam.colourMatrix N (FoamBetween.membrane hup).toSlab *
        SlabFoam.colourMatrix N (h.pinch hD hA hB) *
      (SlabFoam.colourMatrix N (h.pinch hD hA hB) *
        SlabFoam.colourMatrix N (FoamBetween.membrane hdown).toSlab) = 0 := by
  have hr := D.isThinning_pieceThickness r
  have hr' := D.isThinning_pieceThickness r'
  have hr'' := D.isThinning_pieceThickness r''
  have hc1 : (r c : ℕ) = 1 := by rcases hcc with rfl | rfl <;> assumption
  have hc1' : (r c' : ℕ) = 1 := by rcases hcc' with rfl | rfl <;> assumption
  have uK := h.isPathMatrix_up_pinch (N := N) hD hA hB hcc hne hc hup
  have Kd := h.isPathMatrix_pinch_down (N := N) hD hA hB hcc' hne' hc' hdown
  have Z : IsPathMatrix (N := N) hr'' hr' (fun κ κ' => Set.EqOn κ κ' (D.bigonLocal A B)ᶜ)
      (SlabFoam.colourMatrix N (FoamBetween.membrane hup').toSlab *
        (SlabFoam.colourMatrix N (h.pinch hD hA hB) *
          SlabFoam.colourMatrix N (FoamBetween.membrane hdown').toSlab)) := by
    refine (h.isPathMatrix_up hD hA hB hcc' hne' hc' hup').mul
      (h.isPathMatrix_pinch_down hD hA hB hcc hne hc hdown') (fun κ κ'' hκ _ => ⟨fun he => ?_,
        fun ⟨κ', _, ⟨e₁, _⟩, e₂⟩ => e₁.symm.trans e₂⟩)
      fun κ κ₁ κ₂ κ'' _ h₁ h₂ _ e₁ _ e₂ _ =>
        h.eq_of_straight hD hA hB hcc' h₁ h₂ (fun x hx => (e₁.1.trans e₂.1.symm) hx)
          (iff_of_true e₁.2 e₂.2)
    obtain ⟨κ', hκ', e, s⟩ := h.exists_above hD hA hB hcc' hne' hc' hκ
    exact ⟨κ', hκ', ⟨e, s⟩, e.trans he⟩
  refine IsPathMatrix.eq_zero_of_converse (hg := hr') (hg' := hr'')
    (R := fun κ κ' => Set.EqOn κ κ' (D.bigonLocal A B)ᶜ) Z (fun γ γ' hne0 => ?_)
    (fun κ κ' κ'' k k'' e e' => h.eq_of_smooth hD hA hB hcc hne hc k k'' (e.trans e'))
    (fun κ κ₁ κ₂ k₁ k₂ e₁ e₂ => h.eq_of_smooth hD hA hB hcc' hne' hc' k₁ k₂ (e₁.symm.trans e₂))
    (fun κ κ' e => e.symm) hspl (d := -2) (by norm_num) ?_
  · erw [Matrix.mul_apply] at hne0
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    obtain ⟨k, -, e₁⟩ := uK.related γ m (mul_ne_zero_iff.1 hm).1
    obtain ⟨-, k', e₂⟩ := Kd.related m γ' (mul_ne_zero_iff.1 hm).2
    exact ⟨k, k', e₁.trans e₂⟩
  · have hdeg := ((hasWeightDegree_membrane (N := N) hup hP (Or.inl (by omega))).stack
      (h.hasWeightDegree_pinch (N := N) hD hA hB)).stack
      ((h.hasWeightDegree_pinch (N := N) hD hA hB).stack
        (hasWeightDegree_membrane (N := N) hdown hQ' (Or.inr (by omega))))
    have hdeg' := hdeg.stack ((hasWeightDegree_membrane (N := N) hup' hP' (Or.inl (by omega))).stack
      ((h.hasWeightDegree_pinch (N := N) hD hA hB).stack
        (hasWeightDegree_membrane (N := N) hdown' hQ (Or.inr (by omega)))))
    norm_num at hdeg'
    have := SlabFoam.pairsInDegree_colourBlock hdeg' (isFillable_resolution r') (isFillable_resolution r')
    rw [SlabFoam.colourMatrix_stack _ _ (isFillable_resolution r''),
      SlabFoam.colourMatrix_stack _ _ (isFillable_resolution r),
      SlabFoam.colourMatrix_stack _ _ (isFillable_resolution r),
      SlabFoam.colourMatrix_stack _ _ (isFillable_resolution r),
      SlabFoam.colourMatrix_stack _ _ (isFillable_resolution r),
      SlabFoam.colourMatrix_stack _ _ (isFillable_resolution r)] at this
    exact this

open Classical in
/-- **The steps down tell the vectors apart**: a vector on colourings that the step down at one
crossing kills, and the pinch followed by the step down at the other, is zero. -/
theorem eq_zero_of_vecMul
    (hs : IsSquareStep (D.resolution r) (D.resolution r') P)
    (hs' : IsSquareStep (D.resolution r) (D.resolution r'') Q)
    {x : ColourFunction N (D.resolution r)}
    (hx : ∀ γ, ¬ (D.resolution r).IsColouring γ → x γ = 0)
    (h₁ : Matrix.vecMul x (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab) = 0)
    (h₂ : Matrix.vecMul x (SlabFoam.colourMatrix N (h.pinch hD hA hB) *
      SlabFoam.colourMatrix N (FoamBetween.membrane hs').toSlab) = 0) : x = 0 := by
  have hr := D.isThinning_pieceThickness r
  have hr' := D.isThinning_pieceThickness r'
  have hr'' := D.isThinning_pieceThickness r''
  have dc := h.isPathMatrix_down (N := N) hD hA hB hcc hne hc hs
  have Kd := h.isPathMatrix_pinch_down (N := N) hD hA hB hcc' hne' hc' hs'
  have col : ∀ {γ}, x γ ≠ 0 → D.IsPieceColouring (D.pieceThickness r)
      (D.webColour (D.pieceThickness r) γ) := fun {γ} hγ =>
    (isPieceColouring_webColour_iff hr).2 (by_contra fun k => hγ (hx γ k))
  have straight : ∀ γ, D.IsStraightAt c (D.webColour (D.pieceThickness r) γ) → x γ = 0 := by
    intro γ hs0
    by_contra hxγ
    obtain ⟨κ', hκ', e⟩ := h.exists_below hD hA hB hcc hne hc (col hxγ)
    obtain ⟨γ', hγ', rfl⟩ := hκ'.exists_colouring hr'
    refine hxγ (dc.apply_eq_zero h₁ ((isPieceColouring_webColour_iff hr).1 (col hxγ)) hγ'
      ⟨e, hs0⟩ fun δ kδ ⟨eδ, sδ⟩ hδ => absurd ?_ hδ)
    exact webColour_injective (h.eq_of_straight hD hA hB hcc
      ((isPieceColouring_webColour_iff hr).2 kδ) (col hxγ)
      (fun p hp => (eδ.trans e.symm) hp) (iff_of_true sδ hs0))
  funext γ
  by_contra hxγ
  obtain ⟨κ', hκ', e⟩ := h.exists_below hD hA hB hcc' hne' hc' (col hxγ)
  obtain ⟨γ', hγ', rfl⟩ := hκ'.exists_colouring hr''
  refine hxγ (Kd.apply_eq_zero h₂ ((isPieceColouring_webColour_iff hr).1 (col hxγ)) hγ' e
    fun δ kδ eδ hδ => by_contra fun hxδ => hδ ?_)
  exact webColour_injective (h.eq_of_straight hD hA hB hcc
    ((isPieceColouring_webColour_iff hr).2 kδ) (col hxγ) (fun p hp => (eδ.trans e.symm) hp)
    (iff_of_false (fun k => hxδ (straight δ k)) fun k => hxγ (straight γ k)))

end IsParallelBigon

end DrawnDiagram

end GlFoam
