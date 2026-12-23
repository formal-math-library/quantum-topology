/-
The pinch of a standard parallel bigon as a foam.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveWebs
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelNatural
import Canon.Lemmas.FoamCategories.Lasagna.PolygonSlab

/-!
# The pinch of a standard parallel bigon

In a diagram with a standard bigon in the disc the collapse of the bigon is a step round the convex
octagon, so the pinch is the stack of two membranes over the octagon about one centre.

* `FoamCat.StandardBigon.isPolygonStep_pinch`: the step round the octagon.
* `FoamCat.StandardBigon.pinchFoam`, `FoamCat.StandardBigon.foamMap_pinchFoam`: the foam, whose map
  is that of the pinch.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace StandardBigon

/-- The corners of the octagon in the plane. -/
noncomputable def octagonPoints : Fin 8 → ℝ × ℝ := fun j => intPoint (octagon j)

/-- The centre of the membranes of the pinch. -/
noncomputable def octagonCentre : ℝ × ℝ := intPoint (12, 16)

/-- The octagon is convex and turns right about its centre. -/
theorem isConvexFan_octagon : IsConvexFan octagonPoints octagonCentre (-1) := by
  refine ⟨fun j => ?_, fun j k => ?_, intPoint_injective.comp (by decide)⟩
  · fin_cases j <;> simp [octagonPoints, octagonCentre, octagon, intPoint, det2] <;> norm_num
  · fin_cases j <;> fin_cases k <;>
      simp [octagonPoints, octagon, intPoint, det2] <;> norm_num

/-- The corners of the octagon as a set. -/
theorem range_octagonPoints :
    Set.range octagonPoints = intPoint '' {z | z ∈ List.ofFn octagon} := by
  ext x
  simp [octagonPoints, Fin.exists_fin_succ]

/-- A piece present in a thick bigon is a side of the octagon or passes the criterion. -/
theorem octagon_table : ∀ x : Fin 10 ⊕ Fin 2 × Fin 8, pieceWeight (fun _ => 1) x ≠ 0 →
    InRound (pieceEnds x).1 → InRound (pieceEnds x).2 →
    (∃ j, octagon j = (pieceEnds x).1 ∧ octagon (j + 1) = (pieceEnds x).2 ∨
      octagon j = (pieceEnds x).2 ∧ octagon (j + 1) = (pieceEnds x).1) ∨
    ∃ t ∈ ([((0 : ℤ), (-1 : ℤ), (-9 : ℤ)), (0, 1, 23)] : List (ℤ × ℤ × ℤ)),
      OutsideBox (List.ofFn octagon) (pieceEnds x).1 (pieceEnds x).2 t.1 t.2.1 t.2.2 := by
  decide +kernel

variable {N : ℕ} {E : DrawnDiagram} {m : ℕ} {pos : Bool}
  (hs' : SameInside (bigon pos) E disc 0 m) (hf : FitsDisc E disc m) (hu : E.IsUncoloured)
  {r : E.State} (hA : (r (crossingIndex hs' 0) : ℕ) = 1) (hB : (r (crossingIndex hs' 1) : ℕ) = 1)

include hf in
/-- The standard bigon is a parallel bigon. -/
theorem isParallelBigon' : E.IsParallelBigon (crossingIndex hs' 0) (crossingIndex hs' 1) :=
  isParallelBigon hs' convex_disc interior_disc_nonempty hf

/-- The web in which the bigon has collapsed. -/
noncomputable abbrev collapsedWeb : PlaneWeb :=
  E.pieceWeb ((isParallelBigon' hs' hf).isThinning_collapsed hu hA hB)

include hf in
/-- The cycle numbered by eight. -/
theorem octagonPoints_eq (j : Fin 8) : octagonPoints j =
    E.bigonCycle (crossingIndex hs' 0) (crossingIndex hs' 1)
      (Fin.cast (bigonSize_eq hs' convex_disc interior_disc_nonempty hf).symm j) :=
  (bigonPoint_eq hs' convex_disc interior_disc_nonempty hf j).symm

/-- **The collapse is a step round the octagon.** -/
theorem isPolygonStep_pinch : IsPolygonStep (E.resolution r) (collapsedWeb hs' hf hu hA hB) 1
    octagonPoints octagonCentre := by
  classical
  have hstep := isCycleStep_cast (bigonSize_eq hs' convex_disc interior_disc_nonempty hf).symm
    (octagonPoints_eq hs' hf) ((isParallelBigon' hs' hf).isCycleStep hu hA hB)
  refine ⟨hstep.pos, ⟨-1, isConvexFan_octagon⟩, hstep.step, hstep.meet, fun x => ?_,
    hstep.valence⟩
  obtain ⟨y, hy, hyt, hyh⟩ : ∃ y, E.pieceThickness r y ≠ 0 ∧
      unionTail (E.resolution r) (collapsedWeb hs' hf hu hA hB) x = E.pieceTail y ∧
        unionHead (E.resolution r) (collapsedWeb hs' hf hu hA hB) x = E.pieceHead y := by
    rcases x with i | i
    · exact ⟨_, E.pieceThickness_pieceAt r i, rfl, rfl⟩
    · exact ⟨_, mt (((isParallelBigon' hs' hf).isThinning_collapsed hu hA hB).vanish _)
        (thickness_supportAt i), rfl, rfl⟩
  obtain ⟨i, hit, hih, hil⟩ := ResolutionPieces.exists_segment E r y hy
  rw [hyt, hyh, ← hit, ← hih]
  by_cases hin : (E.resolution r).tail i ∈ disc ∧ (E.resolution r).head i ∈ disc
  · have hmem : ((E.resolution r).tail i, (E.resolution r).head i, (E.resolution r).thickness i) ∈
        innerSegments disc (E.resolution r) := ⟨i, hin.1, hin.2, rfl⟩
    rw [innerSegments_bigon hs' hf hu r (fun _ => 1) fun c => by
      fin_cases c
      exacts [hA, hB]] at hmem
    obtain ⟨s, hs, he⟩ := hmem
    simp only [insidePieces, Finset.coe_image, Set.mem_image, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs
    obtain ⟨z, ⟨hz, hz₁, hz₂⟩, rfl⟩ := hs
    obtain ⟨e₁, e₂, -⟩ : intPoint (pieceEnds z).1 = (E.resolution r).tail i ∧
        intPoint (pieceEnds z).2 = (E.resolution r).head i ∧ _ := by
      simpa [realSegment, Prod.ext_iff] using he
    rw [← e₁, ← e₂]
    rcases octagon_table z hz hz₁ hz₂ with ⟨j, hj⟩ | ⟨t, -, ht⟩
    · refine .inl ⟨j, ?_⟩
      simp only [octagonPoints]
      rcases hj with ⟨q₁, q₂⟩ | ⟨q₁, q₂⟩ <;> rw [q₁, q₂]
      exact Set.pair_comm _ _
    · refine .inr ?_
      rw [range_octagonPoints]
      exact hull_inter_segment_of_outside ht
  · have hclear := isClearOutside_resolution convex_disc interior_disc_nonempty hf
      (hasClearSegments_of_strictConvex (agreeOutside true).1 hf) r i
    obtain ⟨hseg, -⟩ := hclear.resolve_left hin
    refine .inr fun p hp => (Set.eq_empty_iff_forall_notMem.1 hseg p ⟨hp.2, ?_⟩).elim
    exact convexHull_min (Set.range_subset_iff.2 octagon_mem_interior)
      convex_disc.interior hp.1

/-- **The pinch as a foam**: down to the collapsed web and back, membranes over the octagon. -/
noncomputable def pinchFoam : FoamBetween (E.resolution r) (E.resolution r) :=
  (FoamBetween.polygonStep (isPolygonStep_pinch hs' hf hu hA hB) 1).stack
    (FoamBetween.polygonStep (isPolygonStep_pinch hs' hf hu hA hB).symm 1)

/-- **Its map is that of the pinch.** -/
theorem foamMap_pinchFoam : StateSpace.foamMap N ℤ (pinchFoam hs' hf hu hA hB) =
    (isParallelBigon' hs' hf).bigonPinchMap N hu hA hB := by
  classical
  have h := isParallelBigon' hs' hf
  have H := h.isCycleStep hu hA hB
  have hT := h.isThinning_collapsed hu hA hB
  have fl := fun j => h.netFlow_cycle hu hA hB j
  have three : E.arcLength (crossingIndex hs' 0, false) + 2 <
      E.bigonSize (crossingIndex hs' 0) := by
    simp only [bigonSize]; omega
  have ex₁ : HasExits (E.resolution r) (E.pieceWeb hT)
      (E.bigonCycle (crossingIndex hs' 0) (crossingIndex hs' 1)) := by
    refine H.hasExits_of_bottom ⟨⟨_, three⟩, ?_⟩ ⟨0, ?_⟩
    · rw [(fl _).1, bigonTurnSign, if_neg (by simp only; omega)]
      norm_num
    · rw [(fl _).1, bigonTurnSign, if_pos (by simp)]
      norm_num
  have ex₂ : HasExits (E.pieceWeb hT) (E.resolution r)
      (E.bigonCycle (crossingIndex hs' 0) (crossingIndex hs' 1) ∘ Fin.rev) := by
    have swap : ∀ p q, (E.resolution r).netFlow q p = -(E.resolution r).netFlow p q :=
      fun p q => by simp [PlaneWeb.netFlow]
    set A := crossingIndex hs' 0
    set B := crossingIndex hs' 1
    have rflow : ∀ k : Fin (E.bigonSize A), (E.resolution r).netFlow
        ((E.bigonCycle A B ∘ Fin.rev) (k + 1).rev)
        ((E.bigonCycle A B ∘ Fin.rev) ((k + 1).rev + 1)) = -E.bigonTurnSign A k := fun k => by
      simp only [Function.comp_apply, Fin.rev_rev]
      rw [show ((k + 1).rev + 1).rev = k by rw [Fin.rev_add, Fin.rev_rev, add_sub_cancel_right],
        swap, (fl k).1]
    refine H.symm.hasExits_of_top ⟨(0 + 1 : Fin (E.bigonSize A)).rev, ?_⟩
      ⟨((⟨_, three⟩ : Fin (E.bigonSize A)) + 1).rev, ?_⟩
    · rw [rflow, bigonTurnSign, if_pos (by simp)]
      norm_num
    · rw [rflow, bigonTurnSign, if_neg (by simp only; omega)]
      norm_num
  obtain ⟨k₁, k₂⟩ := colourMatrix_polygonStep_cast (N := N)
    (bigonSize_eq hs' convex_disc interior_disc_nonempty hf).symm (octagonPoints_eq hs' hf)
    (isPolygonStep_pinch hs' hf hu hA hB) H ⟨ex₁, ex₂⟩ (1 : MvPolynomial.symmetricSubalgebra _ ℤ)
  have dr := E.isDualWeb_resolution N r
  have dT := isDualWeb_pieceWeb hT N
  show _ = ((H.slab 1).stack (H.symm.slab 1)).map dr dr
  rw [pinchFoam, SlabFoam.map_stack dr dT]
  refine (foamMap_stack _ _).trans ?_
  rw [← SlabFoam.map_toSlab dr dT, ← SlabFoam.map_toSlab dT dr]
  exact congrArg₂ LinearMap.comp (SlabFoam.map_congr dT dr fun γ γ' _ _ => by rw [k₂])
    (SlabFoam.map_congr dr dT fun γ γ' _ _ => by rw [k₁])

end StandardBigon

end FoamCat
