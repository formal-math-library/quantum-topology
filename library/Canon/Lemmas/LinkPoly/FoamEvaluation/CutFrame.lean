/-
The state spaces of the resolutions of corresponding cut diagrams.
-/
import Canon.LinkPoly.FoamEvaluation.Complex
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutRenaming
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingDual
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamSubdivision
import Canon.Lemmas.LinkPoly.FoamEvaluation.SplitRename

/-!
# The frame of corresponding diagrams

For corresponding cut diagrams with colour one the state space of a resolution of the first is
that of the corresponding resolution of the second, by cutting, renaming and removing the cuts.
The isomorphisms keep the degrees and commute with the foams of the steps at corresponding
crossings.

* `GlFoam.DrawnDiagram.isDualWeb_cutResolution`: cut resolutions are dual webs.
* `GlFoam.DrawnDiagram.CutMatch.stateSpaceIso`: the isomorphism.
* `GlFoam.DrawnDiagram.CutMatch.map_part_stateSpaceIso`: it keeps the degrees.
* `GlFoam.DrawnDiagram.CutMatch.foamMap_stepFoam_stateSpaceIso`: it commutes with the steps.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- A piece of positive thickness is a segment of the resolution. -/
theorem exists_segment_of_piece (r : D.State) {x : D.Piece} (hx : D.pieceThickness r x ≠ 0) :
    ∃ i, (D.resolution r).tail i = D.pieceTail x ∧ (D.resolution r).head i = D.pieceHead x := by
  have hmem : D.pieceNumber x ∈ D.present r :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [Equiv.symm_apply_apply]⟩
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (D.present r) rfl] at hmem
  obtain ⟨i, hi⟩ := hmem
  have e : D.pieceAt r i = x := by rw [pieceAt, hi, Equiv.symm_apply_apply]
  exact ⟨i, congrArg D.pieceTail e, congrArg D.pieceHead e⟩

/-- A cut resolution is a dual web, having an integral splitting as the resolution has. -/
theorem isDualWeb_cutResolution (cuts : Fin D.numEdges → ℕ) (N : ℕ) (r : D.State) :
    IsDualWeb N (D.cutResolution cuts r) :=
  (((PlaneWeb.isSubdivision_split (Γ := D.resolution r)
    (κ := D.endCuts cuts)).hasIntegralSplitting_iff N).1
      (D.hasIntegralSplitting_resolution N r)).isDualWeb

/-- With colours one, the label of a piece of a ladder depends on the choice alone. -/
theorem pieceThickness_inr_of_one (hD : ∀ e, D.colour e = 1) (r : D.State)
    (c : Fin D.numCrossings) (i : Fin 8) :
    D.pieceThickness r (.inr (c, i)) = ladderLabel 1 1 (r c) i := by
  simp [pieceThickness, rung, leftColour, rightColour, hD]

/-- The sides of the inner quadrilateral are not cut. -/
theorem endCuts_quad (cuts : Fin D.numEdges → ℕ) (c : Fin D.numCrossings) (k : Fin 4 → Fin 4)
    {P : Fin 4 → ℝ × ℝ} (hP : ∀ j, P j = D.node c (Fin.natAdd 4 (k j))) (j : Fin 4) :
    D.endCuts cuts (P j) (P (j + 1)) = 0 ∧ D.endCuts cuts (P (j + 1)) (P j) = 0 := by
  rw [hP, hP]
  exact ⟨D.endCuts_node cuts _ c (Fin.le_def.2 (by simp)),
    D.endCuts_node cuts _ c (Fin.le_def.2 (by simp))⟩

namespace CutMatch

variable {D} {D' : DrawnDiagram} {S : Set (Fin D'.numCrossings)} (m : CutMatch D D' S)
  (hD : ∀ e, D.colour e = 1) (hD' : ∀ e, D'.colour e = 1) {N : ℕ} {π : ℝ × ℝ ≃ ℝ × ℝ}

/-- Steps correspond. -/
theorem isStepAt_iff {r₀ r₁ : D.State} {R₀ R₁ : D'.State} (h₀ : m.Agrees r₀ R₀)
    (h₁ : m.Agrees r₁ R₁) (hpos : ∀ c, D'.IsPositive (m.crossing c).1 ↔ D.IsPositive c)
    (c : Fin D.numCrossings) :
    D'.IsStepAt (m.crossing c).1 R₀ R₁ ↔ D.IsStepAt c r₀ r₁ := by
  simp only [IsStepAt, hpos, h₀.eq_crossing, h₁.eq_crossing]
  refine and_congr ⟨fun h d hd => Fin.ext ?_, fun h d hd => Fin.ext ?_⟩
    (by by_cases hp : D.IsPositive c <;> simp [hp, hpos c])
  · rw [← h₁.eq_crossing, ← h₀.eq_crossing,
      h _ fun e => hd (m.crossing.injective (Subtype.ext e))]
  · by_cases hs : d ∈ S
    · rw [h₁.eq_zero d hs, h₀.eq_zero d hs]
    · obtain ⟨d', hd'⟩ := m.crossing.surjective ⟨d, hs⟩
      have e := congrArg Fin.val (h d' fun e => hd (by rw [← e, hd']))
      rwa [← h₁.eq_crossing d', ← h₀.eq_crossing d', hd'] at e

/-- The isomorphism of the state spaces of corresponding resolutions. -/
noncomputable def stateSpaceIso (hπ : m.Carries π) {r : D.State} {R : D'.State}
    (h : m.Agrees r R) :
    StateSpace N ℤ (D.resolution r) ≃ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution R) :=
  splitRenameEquiv (D.isDualWeb_cutResolution m.cuts N r)
    (D'.isDualWeb_cutResolution m.cuts' N R) (m.isRenaming hD hD' hπ h)

/-- The isomorphism keeps the degrees. -/
theorem map_part_stateSpaceIso (hπ : m.Carries π) {r : D.State} {R : D'.State}
    (h : m.Agrees r R) (j : ℤ) :
    (StateSpace.part N ℤ (D.resolution r) j).map
        ((m.stateSpaceIso (N := N) hD hD' hπ h).toLinearMap.restrictScalars ℤ) =
      StateSpace.part N ℤ (D'.resolution R) j :=
  map_part_splitRenameEquiv _ _ _ j

/-- **The frame.**  The isomorphisms commute with the foams of the steps at corresponding
crossings. -/
theorem foamMap_stepFoam_stateSpaceIso (hπ : m.Carries π) {c : Fin D.numCrossings}
    {r₀ r₁ : D.State} {R₀ R₁ : D'.State} (h₀ : m.Agrees r₀ R₀) (h₁ : m.Agrees r₁ R₁)
    (hpos : ∀ c, D'.IsPositive (m.crossing c).1 ↔ D.IsPositive c)
    (h : D.IsStepAt c r₀ r₁) (h' : D'.IsStepAt (m.crossing c).1 R₀ R₁) :
    (StateSpace.foamMap N ℤ (D'.stepFoam h')).comp
        (m.stateSpaceIso (N := N) hD hD' hπ h₀).toLinearMap =
      (m.stateSpaceIso (N := N) hD hD' hπ h₁).toLinearMap.comp
        (StateSpace.foamMap N ℤ (D.stepFoam h)) := by
  classical
  set c' := (m.crossing c).1 with hc'
  have hn4 : π (D.node c 4) = D'.node c' 4 := hπ.node c 0
  have hn5 : π (D.node c 5) = D'.node c' 5 := hπ.node c 1
  have hn6 : π (D.node c 6) = D'.node c' 6 := hπ.node c 2
  have hn7 : π (D.node c 7) = D'.node c' 7 := hπ.node c 3
  have hlt : ∀ r : D.State, (r c : ℕ) ≤ 1 := fun r => by
    have h := (r c).isLt
    simp only [leftColour, rightColour, hD] at h
    omega
  have e₀ : (R₀ c' : ℕ) = r₀ c := h₀.eq_crossing c
  have e₁ : (R₁ c' : ℕ) = r₁ c := h₁.eq_crossing c
  have := hlt r₀
  have := hlt r₁
  by_cases hp : D.IsPositive c
  · have hp' : D'.IsPositive c' := (hpos c).2 hp
    have hv : (r₀ c : ℕ) = r₁ c + 1 := (if_pos hp).mp h.2
    have v₀ : (r₀ c : ℕ) = 1 := by omega
    have v₁ : (r₁ c : ℕ) = 0 := by omega
    rw [stepFoam, dif_pos hp', stepFoam, dif_pos hp]
    obtain ⟨i, hit, hih⟩ := D.exists_segment_of_piece r₁ (x := .inr (c, 3))
      (by rw [D.pieceThickness_inr_of_one hD, v₁]; decide)
    obtain ⟨i', hit', hih'⟩ := D'.exists_segment_of_piece R₁ (x := .inr (c', 3))
      (by rw [D'.pieceThickness_inr_of_one hD', e₁, v₁]; decide)
    obtain ⟨j, hjt, hjh⟩ := D.exists_segment_of_piece r₀ (x := .inr (c, 5))
      (by rw [D.pieceThickness_inr_of_one hD, v₀]; decide)
    obtain ⟨j', hjt', hjh'⟩ := D'.exists_segment_of_piece R₀ (x := .inr (c', 5))
      (by rw [D'.pieceThickness_inr_of_one hD', e₀, v₀]; decide)
    refine foamMap_membrane_splitRenameEquiv
      (P := ![D.node c 6, D.node c 7, D.node c 4, D.node c 5])
      (Q := ![D'.node c' 6, D'.node c' 7, D'.node c' 4, D'.node c' 5]) _ _
      (D.endCuts_quad m.cuts c ![2, 3, 0, 1] fun k => by fin_cases k <;> rfl)
      (D'.endCuts_quad m.cuts' c' ![2, 3, 0, 1] fun k => by fin_cases k <;> rfl)
      ⟨3, .inr i, hit, hih⟩ ⟨0, .inl j, hjt, hjh⟩ ⟨3, .inr i', hit', hih'⟩
      ⟨0, .inl j', hjt', hjh'⟩ _ _ _ _ _ _
      (fun k => by fin_cases k <;> assumption) ?_ fun k => ?_
    · rw [(D.quadCentre_inner c).2, (D'.quadCentre_inner c').2, hπ.centre]
    · exact iff_of_true (D.det2_inner_centre c k).2 (D'.det2_inner_centre c' k).2
  · have hp' : ¬ D'.IsPositive c' := fun e => hp ((hpos c).1 e)
    have hv : (r₁ c : ℕ) = r₀ c + 1 := (if_neg hp).mp h.2
    have v₁ : (r₁ c : ℕ) = 1 := by omega
    have v₀ : (r₀ c : ℕ) = 0 := by omega
    rw [stepFoam, dif_neg hp', stepFoam, dif_neg hp]
    obtain ⟨i, hit, hih⟩ := D.exists_segment_of_piece r₀ (x := .inr (c, 3))
      (by rw [D.pieceThickness_inr_of_one hD, v₀]; decide)
    obtain ⟨i', hit', hih'⟩ := D'.exists_segment_of_piece R₀ (x := .inr (c', 3))
      (by rw [D'.pieceThickness_inr_of_one hD', e₀, v₀]; decide)
    obtain ⟨j, hjt, hjh⟩ := D.exists_segment_of_piece r₁ (x := .inr (c, 4))
      (by rw [D.pieceThickness_inr_of_one hD, v₁]; decide)
    obtain ⟨j', hjt', hjh'⟩ := D'.exists_segment_of_piece R₁ (x := .inr (c', 4))
      (by rw [D'.pieceThickness_inr_of_one hD', e₁, v₁]; decide)
    refine foamMap_membrane_splitRenameEquiv
      (P := ![D.node c 5, D.node c 4, D.node c 7, D.node c 6])
      (Q := ![D'.node c' 5, D'.node c' 4, D'.node c' 7, D'.node c' 6]) _ _
      (D.endCuts_quad m.cuts c ![1, 0, 3, 2] fun k => by fin_cases k <;> rfl)
      (D'.endCuts_quad m.cuts' c' ![1, 0, 3, 2] fun k => by fin_cases k <;> rfl)
      ⟨0, .inr j, hjt, hjh⟩ ⟨3, .inl i, hit, hih⟩ ⟨0, .inr j', hjt', hjh'⟩
      ⟨3, .inl i', hit', hih'⟩ _ _ _ _ _ _
      (fun k => by fin_cases k <;> assumption) ?_ fun k => ?_
    · rw [(D.quadCentre_inner c).1, (D'.quadCentre_inner c').1, hπ.centre]
    · exact iff_of_false (D.det2_inner_centre c k).1.le.not_gt
        (D'.det2_inner_centre c' k).1.le.not_gt

end CutMatch

end DrawnDiagram

end GlFoam
