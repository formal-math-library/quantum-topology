/-
The finger is the product whose strand turns by the difference of its turns.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Angle
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Straight

/-!
# The finger step

The field of the cut on the finger with the tube has on the edges the angle of the strand, so it
may be replaced by the turning field; then the finger is retracted, and the straight sheet is a
turned product.

## Main results

* `Lasagna.TwistModel.fingerStep`: the finger is a turned product.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **The finger step.** -/
theorem fingerStep (A : Theory.{v} R N) (T : Knot.Tube L) : FingerStep A T := by
  intro k a Φ hΦ
  obtain ⟨σ, hσ, hstraight⟩ := exists_straight_turns A T hΦ
  refine ⟨σ, hσ, fun ε hε θ hv p q G E hG hE d v => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨ϑ, hϑ, hϑe⟩ := exists_hasAngle_cutField_fingerTube hΦ hε hv p q
  -- the same sheet with the turning field
  have e0 : fingerTube = bumpSheet 0 0 := fingerTube_eq
  have hA : HasAngle fingerTube (fingerField Φ fingerTube p q) (fingerAngle Φ p q) :=
    e0 ▸ hasAngle_fingerField_bumpSheet hΦ 0 h0 p q
  obtain ⟨D, hD⟩ := exists_bumpDiagram (T := T) hΦ 0 h0 p q
  rw [← e0] at hD
  have e1 : cabledValue A D (fun _ => d) (fun _ => v) =
      cabledValue A G (fun _ => d) (fun _ => v) := by
    refine cabledValue_eq_of_isIsotopicRel (isIsotopicRel_of_angle
      (isValid_sheetPieces hΦ isSheet_fingerTube (contDiff_cutField hΦ ε θ p q) hϑ.isTransverse)
      (isValid_sheetPieces hΦ isSheet_fingerTube
        (contDiff_sheetField contDiff_const isSheet_fingerTube.contDiff
          (contDiff_fingerAngle Φ p q)) hA.isTransverse)
      (fun j => by cases j <;> exact ⟨rfl, rfl, rfl, rfl⟩) (disjoint_cutPieces hΦ) hG hD
      (θ := fun j => j.elim ϑ fun _ => strandAngle 0)
      (θ' := fun j => j.elim (fingerAngle Φ p q) fun _ => strandAngle 0) (fun j => ?_) (fun j => ?_)
      fun j y hy hw => ?_) _ _
    · cases j
      exacts [hϑ, hasAngle_strandPiece _ _]
    · cases j
      exacts [hA, hasAngle_strandPiece _ _]
    · cases j with
      | some c => exact ⟨rfl, rfl⟩
      | none =>
        have hy' : y ∈ window (bumpSheet 0 0) := e0 ▸ hy
        have hx : y.2 = -1 := by
          have h := (bumpSheet_eventuallyEq_edge 0 0 hw).self_of_nhds.symm.trans hy'.1
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 (show (y.2 + 1) *
            (y.2 ^ 2 - y.2 + 1) = 0 by linear_combination h)).resolve_right
              (by nlinarith [sq_nonneg (y.2 - 1 / 2)]))
        refine ⟨(cutField_eq_laneVec hΦ hw (Or.inl hx)).trans ?_, hϑe y hy hw⟩
        rw [hx]
        exact (sheetField_edge (V := fun _ => laneVec Φ (-1)) hw).symm
  -- the straight sheet
  obtain ⟨S, hS⟩ := exists_bumpDiagram (T := T) hΦ 2 h1 p q
  rw [show bumpSheet 2 1 = fun y => y.2 ^ 3 + 1 from
    funext fun y => (fingerStage_join _ _).2.2] at hS
  rw [← e1, cabledValue_fingerTube_eq_straight hΦ p q hD hS]
  exact hstraight p q S E hS hE d v

end Lasagna.TwistModel

end
