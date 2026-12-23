/-
The contraction of the square at every antiparallel bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCrossMatrices
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCurlMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiFamily
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiPinch
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiSquare
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiThickCount
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution

/-!
# The contraction at an antiparallel bigon

Over a choice at the other crossings the colour matrices of the two corners, of the steps into the
square and of those to the straight strands are entries of a bigon: the pinch is an involution,
the way from the straight strands to the turnbacks vanishes below the top and the four local
states have as many colourings as needed.  So the natural maps of the corners give squares that
contract the local complexes to the diagram pulled straight.

* `GlFoam.DrawnDiagram.IsAntiBigon.exists_bigonEntries`: the entries, with the maps at the corners.
* `GlFoam.DrawnDiagram.IsAntiBigon.hasContraction`: the square contracts.
* `GlFoam.gradedHomotopyEquivalent_of_secondAntiMove`: invariance under the move.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

open LinkPoly.FoamEvaluation

namespace DrawnDiagram

namespace IsAntiBigon

variable {D : DrawnDiagram} {A B : Fin D.numCrossings} {l : Bool} {N : ℕ}
  (h : D.IsAntiBigon A B l) (hD : ∀ x, D.colour x = 1)

/-- Up at the negative corner, into both thick edges. -/
theorem thickStep_negative (o : Fin h.straightened.numCrossings → Fin 2) :
    (∀ d, d ≠ h.straightening.split (.inr 0) →
      h.localChoice hD o ![1, 1] d = h.localChoice hD o ![0, 1] d) ∧
      (h.localChoice hD o ![1, 1] (h.straightening.split (.inr 0)) : ℕ) =
        h.localChoice hD o ![0, 1] (h.straightening.split (.inr 0)) + 1 :=
  splitState_raise hD h.straightening.split 0 o (by decide) (by decide)

/-- Up at the positive corner, into both thick edges. -/
theorem thickStep_positive (o : Fin h.straightened.numCrossings → Fin 2) :
    (∀ d, d ≠ h.straightening.split (.inr 1) →
      h.localChoice hD o ![1, 1] d = h.localChoice hD o ![1, 0] d) ∧
      (h.localChoice hD o ![1, 1] (h.straightening.split (.inr 1)) : ℕ) =
        h.localChoice hD o ![1, 0] (h.straightening.split (.inr 1)) + 1 :=
  splitState_raise hD h.straightening.split 1 o (by decide) (by decide)

variable (N) in
/-- The step into both thick edges. -/
noncomputable def thickRise (o : Fin h.straightened.numCrossings → Fin 2) :
    StateSpace N ℤ (D.resolution (h.localChoice hD o ![0, 1])) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution (h.localChoice hD o ![1, 1])) :=
  riseMap N (h.thickStep_negative hD o).1 (h.thickStep_negative hD o).2

variable (N) in
/-- The step out of both thick edges, with its sign. -/
noncomputable def thickFall (o : Fin h.straightened.numCrossings → Fin 2) :
    StateSpace N ℤ (D.resolution (h.localChoice hD o ![1, 1])) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution (h.localChoice hD o ![1, 0])) :=
  -fallMap N (h.thickStep_positive hD o).1 (h.thickStep_positive hD o).2

/-- The step into both thick edges is natural. -/
theorem isShiftedFamily_thickRise :
    IsShiftedFamily
      (fun o o' => splitTransition hD h.straightening.split N ℤ (o, ![0, 1]) (o', ![0, 1]))
      (fun o o' => splitTransition hD h.straightening.split N ℤ (o, ![1, 1]) (o', ![1, 1]))
      1 (h.thickRise N hD) :=
  ⟨fun _ _ _ hx => riseMap_mem_part _ _ hx,
    comp_splitTransition hD _ hD _ (fun _ => Iff.rfl) _ fun _ o' _ u u' x =>
      foamMap_stepFoam_riseMap
        (fun e => Sum.inr_ne_inl (h.straightening.split.injective e)) _ _
        (h.thickStep_negative hD o').1 (h.thickStep_negative hD o').2 u' u x⟩

/-- So is the step out. -/
theorem isShiftedFamily_thickFall :
    IsShiftedFamily
      (fun o o' => splitTransition hD h.straightening.split N ℤ (o, ![1, 1]) (o', ![1, 1]))
      (fun o o' => splitTransition hD h.straightening.split N ℤ (o, ![1, 0]) (o', ![1, 0]))
      1 (h.thickFall N hD) :=
  IsShiftedFamily.neg (φ := fun o =>
      fallMap N (h.thickStep_positive hD o).1 (h.thickStep_positive hD o).2)
    ⟨fun _ _ _ hx => fallMap_mem_part _ _ hx,
      comp_splitTransition hD _ hD _ (fun _ => Iff.rfl) _ fun _ o' _ u u' x =>
        foamMap_stepFoam_fallMap
          (fun e => Sum.inr_ne_inl (h.straightening.split.injective e)) _ _
          (h.thickStep_positive hD o').1 (h.thickStep_positive hD o').2 u u' x⟩

open Classical in
/-- The matrix of the step into both thick edges. -/
theorem hasColourBlock_thickRise (o : Fin h.straightened.numCrossings → Fin 2) :
    HasColourBlock (h.thickRise N hD o) (colourBlock (SlabFoam.colourMatrix N
      (FoamBetween.membrane (D.isSquareStep_resolution (h.thickStep_negative hD o).1
        (h.thickStep_negative hD o).2)).toSlab)) := by
  rw [thickRise, riseMap, ← SlabFoam.map_toSlab (D.isDualWeb_resolution N _)
    (D.isDualWeb_resolution N _)]
  exact SlabFoam.hasColourBlock_map _ _ _

open Classical in
/-- The matrix of the step out of them. -/
theorem hasColourBlock_thickFall (o : Fin h.straightened.numCrossings → Fin 2) :
    HasColourBlock (h.thickFall N hD o) (-colourBlock (SlabFoam.colourMatrix N
      (FoamBetween.membrane (D.isSquareStep_resolution_symm (h.thickStep_positive hD o).1
        (h.thickStep_positive hD o).2)).toSlab)) := by
  have e := HasColourBlock.zero.sub (SlabFoam.hasColourBlock_map (FoamBetween.membrane
    (D.isSquareStep_resolution_symm (h.thickStep_positive hD o).1
      (h.thickStep_positive hD o).2)).toSlab (D.isDualWeb_resolution N _)
    (D.isDualWeb_resolution N _))
  simpa only [zero_sub, thickFall, fallMap, SlabFoam.map_toSlab] using e

/-- The corner `B` alone is thick at `![0, 1]`. -/
theorem corner_positive : ∀ j : Fin 2, (![0, 1] : Fin 2 → Fin 2) j = if j = 1 then 1 else 0 := by
  decide

/-- The corner `A` alone is thick at `![1, 0]`. -/
theorem corner_negative : ∀ j : Fin 2, (![1, 0] : Fin 2 → Fin 2) j = if j = 0 then 1 else 0 := by
  decide

/-- **The square anticommutes.** -/
theorem square_local (o : Fin h.straightened.numCrossings → Fin 2)
    (x : StateSpace N ℤ (D.resolution (h.localChoice hD o ![0, 1]))) :
    riseMap N (h.localChoice_corner hD corner_negative o).1
        (h.localChoice_corner hD corner_negative o).2
      (fallMap N (h.localChoice_corner hD corner_positive o).1
        (h.localChoice_corner hD corner_positive o).2 x) +
      h.thickFall N hD o (h.thickRise N hD o x) = 0 := by
  have e := h.straightening.component_square hD N o x
  rwa [(h.straightening.component_first hD N o).1, (h.straightening.component_first hD N o).2,
    (h.straightening.component_last hD N o).1, (h.straightening.component_last hD N o).2] at e

open Classical in
/-- **The entries at the bigon**, and the maps at its two corners that have them. -/
theorem exists_bigonEntries (hN : 2 ≤ N) :
    ∃ (m : CurlMaps N (h.circleTransition N hD)
        (fun o o' => splitTransition hD h.straightening.split N ℤ (o, ![0, 0]) (o', ![0, 0]))
        (fun o o' => splitTransition hD h.straightening.split N ℤ (o, ![0, 1]) (o', ![0, 1])))
      (m' : CurlMaps N (h.circleTransition N hD)
        (fun o o' => splitTransition hD h.straightening.split N ℤ (o, ![0, 0]) (o', ![0, 0]))
        (fun o o' => splitTransition hD h.straightening.split N ℤ (o, ![1, 0]) (o', ![1, 0])))
      (T : ∀ o, BigonEntries N {γ // γ ∈ (h.circleWeb hD o).colourings N}
        {γ // γ ∈ (D.resolution (h.localChoice hD o ![0, 0])).colourings N}
        {γ // γ ∈ (D.resolution (h.localChoice hD o ![0, 1])).colourings N}
        {γ // γ ∈ (D.resolution (h.localChoice hD o ![1, 0])).colourings N}
        {γ // γ ∈ (D.resolution (h.localChoice hD o ![1, 1])).colourings N}
        {γ // γ ∈ (h.straightened.resolution (h.straightChoice hD o)).colourings N}),
      (∀ o, (T o).left = m.entries o) ∧ (∀ o, (T o).right = m'.entries o) ∧
      (∀ o, HasColourBlock (h.thickRise N hD o) (T o).rise) ∧
      (∀ o, HasColourBlock (h.thickFall N hD o) (T o).fall) ∧
      (∀ o, HasColourBlock (h.straightUp N hD o) (T o).straightIn) ∧
      (∀ o, HasColourBlock (h.straightDown N hD o) (T o).straightOut) ∧
      (∀ o, m.down o = fallMap N (h.localChoice_corner hD corner_positive o).1
        (h.localChoice_corner hD corner_positive o).2) ∧
      ∀ o, m'.up o = riseMap N (h.localChoice_corner hD corner_negative o).1
        (h.localChoice_corner hD corner_negative o).2 := by
  have hA₀ := fun o => h.val_localChoice hD o ![0, 0] 0
  have hB₀ := fun o => h.val_localChoice hD o ![0, 0] 1
  choose join _ _ hT using fun o => h.exists_cornerEntries hD (by omega) (hA₀ o) (hB₀ o)
    (hasIntegralSplitting_pieceWeb _ N) (h.isCycleStep_circleWeb hD o)
  choose TB _ _ cupB capB upB downB using fun o =>
    hT o (h.straightening.split (.inr 1)) (.inr rfl) _
      (h.localChoice_corner hD corner_positive o).1 (h.localChoice_corner hD corner_positive o).2
  choose TA _ _ cupA capA upA downA using fun o =>
    hT o (h.straightening.split (.inr 0)) (.inl rfl) _
      (h.localChoice_corner hD corner_negative o).1 (h.localChoice_corner hD corner_negative o).2
  refine ⟨h.cornerMaps hD corner_positive TB cupB capB upB downB,
    h.cornerMaps hD corner_negative TA cupA capA upA downA, fun o =>
    { left := TB o
      right := TA o
      cup_eq := fun j => (cupA o j).trans (cupB o j).symm
      rise := colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane
        (D.isSquareStep_resolution (h.thickStep_negative hD o).1
          (h.thickStep_negative hD o).2)).toSlab)
      fall := -colourBlock (SlabFoam.colourMatrix N (FoamBetween.membrane
        (D.isSquareStep_resolution_symm (h.thickStep_positive hD o).1
          (h.thickStep_positive hD o).2)).toSlab)
      straightIn := colourBlock (SlabFoam.colourMatrix N
        ((h.isCycleStep_straightChoice hD o).slab 1))
      straightOut := colourBlock (SlabFoam.colourMatrix N
        ((h.isCycleStep_straightChoice hD o).symm.slab 1))
      two_le := hN
      square_zero := ?_
      round_sq := ?_
      straightIn_fall_cap := ?_
      card_eq := ?_ }, fun o => ?_, fun o => ?_, fun o => ?_, fun o => ?_, fun o => ?_,
    fun o => ?_, fun o => ?_, fun o => ?_⟩
  · -- the square
    have blockL := ((h.cornerMaps hD corner_positive TB cupB capB upB downB).block_down o).comp
      ((h.cornerMaps hD corner_negative TA cupA capA upA downA).block_up o)
    simp only [cornerMaps_entries, cornerMaps_down, cornerMaps_up] at blockL
    refine (blockL.add ((h.hasColourBlock_thickRise hD o).comp
      (h.hasColourBlock_thickFall hD o))).eq_matrix ?_ (D.hasIntegralSplitting_resolution N _)
      (D.isDualWeb_resolution N _)
    convert HasColourBlock.zero using 1
    exact LinearMap.ext fun x => h.square_local hD o x
  · have hA₁ := h.val_localChoice hD o ![1, 1] 0
    have hB₁ := h.val_localChoice hD o ![1, 1] 1
    exact h.pinch_sq hD (rung_thick hD hA₁ hB₁).1 (rung_thick hD hA₁ hB₁).2
      (h.isCycleStep_straightChoice hD o) hN (h.straightened.hasIntegralSplitting_resolution N _)
      (h.hasWeightDegree_straight hD hA₁ hB₁ (h.isCycleStep_straightChoice hD o)).1
      (h.hasWeightDegree_straight hD hA₁ hB₁ (h.isCycleStep_straightChoice hD o)).2
  · intro k hk
    have hA₁ := h.val_localChoice hD o ![1, 1] 0
    have hB₁ := h.val_localChoice hD o ![1, 1] 1
    have hflow := h.netFlow_circle hD (rung_smoothed hD (hA₀ o) (hB₀ o)).1
      (rung_smoothed hD (hA₀ o) (hB₀ o)).2
    have hdeg := h.hasWeightDegree_straight (N := N) hD hA₁ hB₁
      (h.isCycleStep_straightChoice hD o)
    have e := h.straight_fall_cap_eq_zero hD hA₁ hB₁
      (fun d hd => ((h.thickStep_positive hD o).1 d hd).symm)
      (h.val_localChoice hD o ![1, 0] 1)
      (fun d hd => ((h.localChoice_corner hD corner_negative o).1 d hd).symm) (hA₀ o)
      (h.isCycleStep_straightChoice hD o) (h.isCycleStep_circleWeb hD o)
      (D.isSquareStep_resolution_symm (h.thickStep_positive hD o).1 (h.thickStep_positive hD o).2)
      (D.isSquareStep_resolution (h.thickStep_positive hD o).1 (h.thickStep_positive hD o).2)
      (D.isSquareStep_resolution_symm (h.localChoice_corner hD corner_negative o).1
        (h.localChoice_corner hD corner_negative o).2)
      (D.isSquareStep_resolution (h.localChoice_corner hD corner_negative o).1
        (h.localChoice_corner hD corner_negative o).2)
      (.inr rfl) (.inl rfl) (.inr rfl) (.inl rfl) (IsThinning.isFillable _)
      (h.straightened.hasIntegralSplitting_resolution N _) hdeg.1 hdeg.2
      (fun j => ((h.isCycleStep_circleWeb hD o).hasWeightDegree_plain hflow
        (MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) j)).1)
      (fun j => ((h.isCycleStep_circleWeb hD o).hasWeightDegree_plain hflow
        (MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) j)).2) hk
    rw [downA o, capA o k, Matrix.mul_neg, Matrix.neg_mul, e, neg_zero]
  · simp only [Fintype.card_coe]
    have e := h.card_colourings_sum hD hN (hA₀ o) (hB₀ o)
      (h.localChoice_corner hD corner_positive o).1 (h.val_localChoice hD o ![0, 1] 1)
      (h.thickStep_negative hD o).1 (h.val_localChoice hD o ![1, 1] 0)
      (h.isCycleStep_circleWeb hD o) (h.isCycleStep_straightChoice hD o)
      (h.localChoice_corner hD corner_negative o).1 (h.val_localChoice hD o ![1, 0] 0)
    omega
  · simp only [cornerMaps_entries]
  · simp only [cornerMaps_entries]
  · exact h.hasColourBlock_thickRise hD o
  · exact h.hasColourBlock_thickFall hD o
  · exact SlabFoam.hasColourBlock_map _ _ _
  · exact SlabFoam.hasColourBlock_map _ _ _
  · simp only [cornerMaps_down]
  · simp only [cornerMaps_up]

/-- **The square at an antiparallel bigon contracts** to the bigon pulled straight. -/
theorem hasContraction (hN : 2 ≤ N) : h.straightening.HasContraction hD N := by
  classical
  obtain ⟨m, m', T, hl, hr, hrise, hfall, hin, hout, hm, hm'⟩ := h.exists_bigonEntries hD hN
  refine BigonStraightening.hasContraction_of_squares
    (m.bigonSquares m' T hl hr hrise hfall hin hout (fun _ => D.isDualWeb_resolution N _)
      (fun _ => D.isDualWeb_resolution N _)
      (fun _ => h.straightened.isDualWeb_resolution N _) hN (h.isShiftedFamily_thickRise hD)
      (h.isShiftedFamily_thickFall hD) (h.isShiftedFamily_straightUp hD)
      (h.isShiftedFamily_straightDown hD)) (fun o => ?_) (fun o => ?_) (fun o => ?_) (fun o => ?_)
  · exact (hm o).trans (h.straightening.component_first hD N o).1.symm
  · exact (h.straightening.component_first hD N o).2.symm
  · exact (hm' o).trans (h.straightening.component_last hD N o).1.symm
  · exact (h.straightening.component_last hD N o).2.symm

end IsAntiBigon

end DrawnDiagram

open Diagram in
/-- **Invariance under the antiparallel second move.**  Two uncoloured diagrams whose codes differ
by the move have complexes that are homotopy equivalent keeping the degrees, for two pigments or
more. -/
theorem gradedHomotopyEquivalent_of_secondAntiMove {N : ℕ} (hN : 2 ≤ N) {D D' : DrawnDiagram}
    {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {firstPositive : Bool}
    (hD : ∀ e, D.colour e = 1) (hD' : ∀ e, D'.colour e = 1) (hP : D.IsCodedBy P o)
    (hP' : D'.IsCodedBy P' o')
    (hm : PD.IsOrientedMove (.inr (.inl (false, firstPositive))) ⟨P, o⟩ ⟨P', o'⟩) :
    DrawnDiagram.GradedHomotopyEquivalent N ℤ D D' :=
  gradedHomotopyEquivalent_of_secondAnti N
    (fun _ _ _ _ h hD => h.hasContraction hD hN) hD hD' hP hP' hm

end GlFoam
