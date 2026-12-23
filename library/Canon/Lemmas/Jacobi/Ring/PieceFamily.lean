/-
The densities of pieces on the laps of a thin ring.
-/
import Canon.Lemmas.Jacobi.Invariance.Coordinates
import Canon.Lemmas.Jacobi.Ring.Pattern.LapCells
import Canon.Lemmas.Jacobi.Ring.SumCoordinates

/-!
# Pieces on the laps are a density family

A piece is a pattern with one cluster at its first leg, the laps of the legs being their lines.  The
form of the piece on the moving laps is the form of this pattern on the lines, so it is integrable
over one period.

## Main results

* `Jacobi.ThinRing.integrable_movingPieceDensity`
* `Jacobi.ThinRing.isDensityFamily_movingPieceDensity`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.ThinRing

open Strands
open Convergence (Config configBasis)
open Invariance (configVec configVec_configBasis measurePreserving_configVec)

variable {n : ℕ} (Q : Piece n)

/-- The pattern of a piece: one cluster at the first leg. -/
def piecePattern : Pattern Q.t (Q.s + 1) n where
  anchor := fun _ => Sum.inr 0
  lap l := ⟨n + (Q.col l : ℕ) - (Q.col 0 : ℕ), by
    have := (Q.col l).isLt
    omega⟩

theorem valid_piecePattern : (piecePattern Q).Valid where
  idem _ := rfl
  first _ := by simp [piecePattern, Pattern.rank]
  lap_self l hl := by
    obtain rfl : (0 : Fin (Q.s + 1)) = l := Sum.inr_injective hl
    simp [Pattern.winding, piecePattern]

variable {R : RingData} (Q : Piece R.laps)

/-- No vertex of a piece is alone. -/
theorem not_isLone_piecePattern (v : Fin Q.t ⊕ Fin (Q.s + 1)) :
    ¬(piecePattern Q).IsLone v := fun h => by
  have h0 : Sum.inr 0 = v := h (Sum.inr 0) rfl
  exact Q.loopFree (Sum.inr 0)
    ((h (Diagram.vertexOf (Q.graph.pair (Sum.inr 0))) rfl).trans h0.symm)

theorem fits_piecePattern : (piecePattern Q).Fits Q.col := fun l a hla => by
  obtain rfl : (0 : Fin (Q.s + 1)) = a := Sum.inr_injective hla
  have := (Q.col (0 : Fin (Q.s + 1))).isLt
  simp only [Pattern.winding, piecePattern]
  omega

theorem clustered_piecePattern : (piecePattern Q).Clustered Q.graph where
  leg _ _ := ⟨0, rfl⟩
  closed _ _ _ _ := rfl
  linked v := (Q.connected v).lift id fun _ _ h => ⟨rfl, h⟩

/-- The points on the lines are those of the piece on the moving laps. -/
theorem linePoint_piecePattern (z : Config Q.t (Q.s + 1)) :
    (piecePattern Q).linePoint Q.col z =
      movingPoint (deriv R.base) (lapLine R) Q.col 0 (configVec z) := by
  funext v
  rw [Pattern.linePoint, if_neg (not_isLone_piecePattern Q v)]
  rcases v with i | l
  · rfl
  · by_cases hl : l = 0
    · subst hl
      simp [movingPoint, Strands.height, Pattern.offset, Pattern.IsAnchor, Pattern.anchorParam,
        piecePattern, Invariance.configVec_inr]
    · simp [movingPoint, Strands.height, coordinate, Pattern.offset, Pattern.IsAnchor,
        Pattern.anchorParam, piecePattern, Invariance.configVec_inr, hl, Ne.symm hl]

/-- The form on the lines is that of the piece on the moving laps. -/
theorem lineDensity_piecePattern (z : Config Q.t (Q.s + 1)) :
    (piecePattern Q).lineDensity Q.col Q.graph z =
      movingDensity (deriv R.base) (lapLine R) Q.col 0 Q.graph (configVec z) := by
  have hT : Differentiable ℝ (deriv R.base) :=
    (contDiff_infty_iff_deriv.1 R.base_smooth).2.differentiable (by simp)
  have hA : ∀ i, Differentiable ℝ (lapLine R i) := fun i =>
    (contDiff_lapLine R i).differentiable (by simp)
  have hd : HasFDerivAt ((piecePattern Q).linePoint Q.col)
      ((fderiv ℝ (movingPoint (deriv R.base) (lapLine R) Q.col 0) (configVec z)).comp
        configVec.toContinuousLinearMap) z := by
    rw [show (piecePattern Q).linePoint Q.col =
      fun z => movingPoint (deriv R.base) (lapLine R) Q.col 0 (configVec z) from
        funext (linePoint_piecePattern Q)]
    exact (differentiable_movingPoint hT hA Q.col 0 (configVec z)).hasFDerivAt.comp z
      configVec.hasFDerivAt
  rw [Pattern.lineDensity, movingDensity, linePoint_piecePattern, hd.fderiv]
  refine congrArg _ (funext fun a => ?_)
  rw [ContinuousLinearMap.comp_apply]
  exact congrArg _ (configVec_configBasis a)

/-- The configurations of a piece are the coordinates of its pattern on the lines. -/
theorem lineDomain_piecePattern :
    (piecePattern Q).lineDomain Q.col =
      configVec ⁻¹' movingDomain Q.col 0 (Ioo 0 (2 * Real.pi)) := by
  have ho : ∀ (z : Config Q.t (Q.s + 1)) l, (piecePattern Q).offset z l =
      Strands.height 0 l (configVec z) := fun z l => by
    by_cases hl : l = 0
    · subst hl
      simp [Strands.height, Pattern.offset, Pattern.IsAnchor, piecePattern]
    · simp [Strands.height, coordinate, Pattern.offset, Pattern.IsAnchor, piecePattern,
        Invariance.configVec_inr, hl, Ne.symm hl]
  ext z
  simp only [Pattern.lineDomain, movingDomain, mem_preimage, mem_ofPred_eq, ← ho]
  refine ⟨fun h => ⟨h.1 0 rfl, fun l l' hc hlt => ?_⟩, fun h => ⟨fun a ha => ?_, fun a b hab => ?_⟩⟩
  · rcases h.2 l l' hlt with hlt' | ⟨-, hu | ⟨-, ho'⟩⟩
    · exact absurd hlt' (hc ▸ lt_irrefl _)
    · exact absurd hu (lt_irrefl _)
    · exact ho'
  · obtain rfl : (0 : Fin (Q.s + 1)) = a := Sum.inr_injective ha
    exact h.1
  · rcases (Q.monotone hab.le).lt_or_eq with hc | hc
    · exact Or.inl hc
    · exact Or.inr ⟨hc, Or.inr ⟨rfl, h.2 a b hc hab⟩⟩

/-- **The form of a piece on the moving laps is integrable over a period.** -/
theorem integrable_movingPieceDensity :
    Integrable (movingPieceDensity (deriv R.base) (lapLine R) (Ioo 0 (2 * Real.pi)) Q) := by
  have hint := Pattern.integrableOn_lineDensity (valid_piecePattern Q) (fits_piecePattern Q)
    Q.loopFree (clustered_piecePattern Q)
  rw [lineDomain_piecePattern, show (piecePattern Q).lineDensity Q.col Q.graph =
    movingDensity (deriv R.base) (lapLine R) Q.col 0 Q.graph ∘ configVec from
      funext (lineDensity_piecePattern Q)] at hint
  rw [movingPieceDensity, integrable_indicator_iff (measurableSet_movingDomain _ _ measurableSet_Ioo)]
  exact (measurePreserving_configVec.integrableOn_comp_preimage
    configVec.toHomeomorph.toMeasurableEquiv.measurableEmbedding).1 hint

/-- **The moving pieces on the laps of a thin ring are a density family.** -/
theorem isDensityFamily_movingPieceDensity (R : RingData) :
    IsDensityFamily (movingPieceDensity (deriv R.base) (lapLine R) (Ioo 0 (2 * Real.pi)))
      (movingPieceParameter (n := R.laps)) where
  integrable Q := integrable_movingPieceDensity Q
  measurable _ := measurable_pi_apply _
  level Q c := by
    have h0 : ∀ᵐ x : Strands.Coord Q.t (Q.s + 1), x (Sum.inr 0) ≠ c :=
      (Measure.quasiMeasurePreserving_eval (μ := fun _ : HalfEdge (Fin Q.t) (Fin (Q.s + 1)) =>
        (volume : Measure ℝ)) (Sum.inr 0)).ae
        (show ∀ᵐ y : ℝ, y ≠ c by simp [ae_iff])
    filter_upwards [h0] with x hx h
    exact absurd h hx

end Jacobi.ThinRing

end
