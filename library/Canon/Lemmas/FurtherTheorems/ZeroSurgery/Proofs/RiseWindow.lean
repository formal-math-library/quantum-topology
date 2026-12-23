/-
The rises of the turns of two sheets.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossSum

/-!
# The rises of two turns

The lift of a pair of sheets is a whole number and the difference of their turns, the level function
that number and the difference of the rises of the turns.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_lift_eq`
-/

noncomputable section

open Set Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold

namespace FurtherTheorems.ZeroSurgery

variable {w : ℝ}

/-- The rise is symmetric about a half. -/
theorem riseWindow_neg (w t : ℝ) : riseWindow w (-t) = 1 - riseWindow w t := by
  rw [riseWindow, riseWindow, ← smoothTransition_one_sub]
  congr 1
  ring

/-- The rise orders the numbers in the window. -/
theorem le_of_riseWindow_le (hw : 0 < w) {s t : ℝ} (h : riseWindow w s ≤ riseWindow w t)
    (hs : riseWindow w s ∈ Ioo (0 : ℝ) 1) : s ≤ t := by
  by_contra! h1
  exact h1.ne' (eq_of_riseWindow_eq hw (h.antisymm (monotone_riseWindow hw h1.le)) hs)

/-- The rise is three quarters in the middle of the second half of the window. -/
theorem exists_riseWindow_eq (hw : 0 < w) : ∃ c ∈ Ioo 0 w, riseWindow w c = 3 / 4 := by
  have hc : ContinuousOn (riseWindow w) (Icc 0 w) := contDiff_riseWindow.continuous.continuousOn
  obtain ⟨c, hc, h⟩ := intermediate_value_Icc hw.le hc
    (show (3 / 4 : ℝ) ∈ Icc (riseWindow w 0) (riseWindow w w) by
      rw [riseWindow_zero, riseWindow_of_ge hw le_rfl]
      constructor <;> norm_num)
  refine ⟨c, ⟨hc.1.lt_of_ne ?_, hc.2.lt_of_ne ?_⟩, h⟩
  · rintro rfl
    rw [riseWindow_zero] at h
    norm_num at h
  · rintro rfl
    rw [riseWindow_of_ge hw le_rfl] at h
    norm_num at h

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {v : N → ℝ} {V : Set N}

/-- The correction of the staircase at a point of the circle. -/
theorem periodicTurn_stairOff (hw : 0 < w) (hw4 : w ≤ 1 / 4) {z : ℂ} (hz : ‖z‖ = 1) :
    periodicTurn (stairOff w) z = riseWindow w (turn z) - turn z := by
  obtain ⟨h1, h2⟩ := turn_mem_Ioc z
  have h3 := stair_eq hw hw4 (θ := turn z) 0 (by
    rw [Int.cast_zero, sub_zero, abs_le]
    constructor <;> linarith)
  rw [periodicTurn_eq (periodic_stairOff w) (by rw [Complex.normSq_eq_norm_sq, hz]; norm_num)
    (norm_mul_exp_turn z), stairOff, h3]
  simp

/-- In the piece the lift is a whole number and the difference of the turns, the level function that
number and the difference of their rises. -/
theorem exists_lift_eq (hd : P.IsLiftedPair φ ψ v V) (hw : 0 < w) (hw4 : w ≤ 1 / 4) {x : N}
    (hx : x ∈ P.side) : ∃ m : ℤ, v x = m + (turn (φ x) - turn (ψ x)) ∧
      levelFun w v φ ψ x = m + (riseWindow w (turn (φ x)) - riseWindow w (turn (ψ x))) := by
  obtain ⟨m, hm⟩ := hd.exists_levelFun_eq hw hw4 (hd.side_subset hx)
  refine ⟨m, ?_, hm⟩
  rw [levelFun, periodicTurn_stairOff hw hw4 (hd.isSheet_left.norm_eq_one x hx),
    periodicTurn_stairOff hw hw4 (hd.isSheet_right.norm_eq_one x hx)] at hm
  linarith

end FurtherTheorems.ZeroSurgery

end
