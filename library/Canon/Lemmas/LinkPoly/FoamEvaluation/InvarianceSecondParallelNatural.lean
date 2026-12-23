/-
The maps at a parallel bigon commute with the steps elsewhere.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexCommute
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.StepNaturality

/-!
# Naturality at a parallel bigon

The steps at the other crossings commute with the membranes at a crossing in either direction, and
with the pinch of a bigon that has neither of them as a corner.

* `GlFoam.DrawnDiagram.foamMap_stepFoam_riseMap`, `GlFoam.DrawnDiagram.foamMap_stepFoam_fallMap`:
  the membranes.
* `GlFoam.DrawnDiagram.IsParallelBigon.foamMap_stepFoam_bigonPinchMap`: the pinch.
-/

namespace GlFoam

open FoamBetween

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {A B c d : Fin D.numCrossings} {r r' s s' : D.State}

/-- Both directions round the inner points of a crossing have the sides of its square. -/
theorem isSquareOf_ladder (c : Fin D.numCrossings) :
    D.IsSquareOf c ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∧
      D.IsSquareOf c ![D.node c 6, D.node c 7, D.node c 4, D.node c 5] := by
  have sides : ∀ P : Fin 4 → ℝ × ℝ, Finset.univ.image (fun k => s(P k, P (k + 1))) =
      {s(P 0, P 1), s(P 1, P 2), s(P 2, P 3), s(P 3, P 0)} := fun P => by
    rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    simp
  constructor <;>
  · rw [IsSquareOf, sides, squarePieces_eq, Finset.image_image]
    ext z
    simp [pieceEnds, pieceTail, pieceHead, ladderSource, ladderTarget,
      Sym2.eq_swap (a := D.node c 6) (b := D.node c 7),
      Sym2.eq_swap (a := D.node c 7) (b := D.node c 4),
      Sym2.eq_swap (a := D.node c 4) (b := D.node c 5),
      Sym2.eq_swap (a := D.node c 6) (b := D.node c 5)]
    try tauto

/-- A step changes the choice by one. -/
theorem IsStepAt.unit (u : D.IsStepAt c r r') :
    (r' c : ℕ) = r c + 1 ∨ (r c : ℕ) = r' c + 1 := by
  classical
  have h := u.2
  split_ifs at h
  exacts [.inr h, .inl h]

section Membrane

variable (hcd : c ≠ d) (hne : ∀ e, e ≠ c → r e = r' e) (hc : (r c : ℕ) = r' c + 1)
  (hne' : ∀ e, e ≠ c → s e = s' e) (hc' : (s c : ℕ) = s' c + 1) (u : D.IsStepAt d r s)
  (u' : D.IsStepAt d r' s')
include hcd

/-- **The membrane up** commutes with the steps elsewhere. -/
theorem foamMap_stepFoam_riseMap (x : StateSpace N ℤ (D.resolution r')) :
    StateSpace.foamMap N ℤ (D.stepFoam u) (riseMap N hne hc x) =
      riseMap N hne' hc' (StateSpace.foamMap N ℤ (D.stepFoam u') x) := by
  obtain ⟨Q, hQs, eQ, hQ⟩ := D.exists_stepFoam_eq u
  obtain ⟨Q', hQs', eQ', hQ'⟩ := D.exists_stepFoam_eq u'
  rw [eQ, eQ']
  exact LinearMap.congr_fun (StateSpace.foamMap_comp_eq_of_colourMatrix _ _ _ _
    (D.colourMatrix_exchange (u₁ := D.isSquareStep_resolution hne hc) (u₂ := hQs) (v₁ := hQs')
      (v₂ := D.isSquareStep_resolution hne' hc') hcd hne u.1 u'.1 hne' (.inl hc) u.unit (.inl hc')
      u'.unit (u.1 c hcd).symm (hne' d hcd.symm).symm (isSquareOf_ladder c).1 hQ hQ'
      (isSquareOf_ladder c).1)) x

/-- **The membrane down** commutes with the steps elsewhere. -/
theorem foamMap_stepFoam_fallMap (x : StateSpace N ℤ (D.resolution r)) :
    StateSpace.foamMap N ℤ (D.stepFoam u') (fallMap N hne hc x) =
      fallMap N hne' hc' (StateSpace.foamMap N ℤ (D.stepFoam u) x) := by
  obtain ⟨Q, hQs, eQ, hQ⟩ := D.exists_stepFoam_eq u
  obtain ⟨Q', hQs', eQ', hQ'⟩ := D.exists_stepFoam_eq u'
  rw [eQ, eQ']
  exact LinearMap.congr_fun (StateSpace.foamMap_comp_eq_of_colourMatrix _ _ _ _
    (D.colourMatrix_exchange (u₁ := D.isSquareStep_resolution_symm hne hc) (u₂ := hQs')
      (v₁ := hQs) (v₂ := D.isSquareStep_resolution_symm hne' hc') hcd
      (fun e he => (hne e he).symm) u'.1 u.1 (fun e he => (hne' e he).symm) (.inr hc) u'.unit
      (.inr hc') u.unit (u'.1 c hcd).symm (hne' d hcd.symm) (isSquareOf_ladder c).2 hQ' hQ
      (isSquareOf_ladder c).2)) x

end Membrane

namespace IsParallelBigon

variable (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
include h hD

omit h hD in
/-- The cycle misses the inner points of the other crossings. -/
theorem bigonCycle_ne_node (hdA : d ≠ A) (hdB : d ≠ B) (i : Fin (D.bigonSize A)) (j : Fin 8)
    (hj : 4 ≤ j) : D.bigonCycle A B i ≠ D.node d j := by
  simp only [bigonCycle, bigonPoint]
  split_ifs
  all_goals first
    | exact D.arcPoint_ne_node _ _ _ hj
    | exact fun e => hdA (D.inner_inj (by decide) e).1.symm
    | exact fun e => hdB (D.inner_inj (by decide) e).1.symm

/-- **The pinch** commutes with the steps at the other crossings. -/
theorem foamMap_stepFoam_bigonPinchMap (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1)
    (hA' : (s A : ℕ) = 1) (hB' : (s B : ℕ) = 1) (hdA : d ≠ A) (hdB : d ≠ B)
    (u : D.IsStepAt d r s) (x : StateSpace N ℤ (D.resolution r)) :
    StateSpace.foamMap N ℤ (D.stepFoam u) (h.bigonPinchMap N hD hA hB x) =
      h.bigonPinchMap N hD hA' hB' (StateSpace.foamMap N ℤ (D.stepFoam u) x) := by
  have hT := h.isThinning_collapsed hD hA hB
  have hT' := h.isThinning_collapsed hD hA' hB'
  have H := h.isCycleStep hD hA hB
  have H' := h.isCycleStep hD hA' hB'
  rw [bigonPinchMap, bigonPinchMap, pinch, pinch,
    SlabFoam.map_stack (D.isDualWeb_resolution N r) (isDualWeb_pieceWeb hT N),
    SlabFoam.map_stack (D.isDualWeb_resolution N s) (isDualWeb_pieceWeb hT' N)]
  simp only [LinearMap.comp_apply]
  have three : D.arcLength (A, false) + 2 < D.bigonSize A := by simp only [bigonSize]; omega
  have fl := fun j => h.netFlow_cycle hD hA hB j
  refine foamMap_slab_stepFoam_comm₂ u u u (fun y => ?_) H H' H.symm H'.symm 1 1
    (bigonCycle_ne_node hdA hdB)
    (fun i => bigonCycle_ne_node hdA hdB i.rev) ?_ ?_ _ _ _ _ _ _ x
  · rw [h.collapsedThickness_eq hD hA' hB', h.collapsedThickness_eq hD hA hB]
    ring
  · refine H.hasExits_of_bottom ⟨⟨_, three⟩, ?_⟩ ⟨0, ?_⟩
    · rw [(fl _).1, bigonTurnSign, if_neg (by simp only; omega)]
      norm_num
    · rw [(fl _).1, bigonTurnSign, if_pos (by simp)]
      norm_num
  · have swap : ∀ p q, (D.resolution r).netFlow q p = -(D.resolution r).netFlow p q := fun p q => by
      simp [PlaneWeb.netFlow]
    have rflow : ∀ k : Fin (D.bigonSize A), (D.resolution r).netFlow
        ((D.bigonCycle A B ∘ Fin.rev) (k + 1).rev)
        ((D.bigonCycle A B ∘ Fin.rev) ((k + 1).rev + 1)) = -D.bigonTurnSign A k := fun k => by
      simp only [Function.comp_apply, Fin.rev_rev]
      rw [show ((k + 1).rev + 1).rev = k by rw [Fin.rev_add, Fin.rev_rev, add_sub_cancel_right],
        swap, (fl k).1]
    refine H.symm.hasExits_of_top ⟨(0 + 1 : Fin (D.bigonSize A)).rev, ?_⟩
      ⟨((⟨_, three⟩ : Fin (D.bigonSize A)) + 1).rev, ?_⟩
    · rw [rflow, bigonTurnSign, if_pos (by simp)]
      norm_num
    · rw [rflow, bigonTurnSign, if_neg (by simp only; omega)]
      norm_num

end IsParallelBigon

end DrawnDiagram

end GlFoam
