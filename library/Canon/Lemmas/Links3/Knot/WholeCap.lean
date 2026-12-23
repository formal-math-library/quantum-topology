/-
The cap from the time `0` to the time `1` as a handle piece.
-/
import Canon.Lemmas.Links3.Knot.HandleExamples
import Canon.Lemmas.Links3.Knot.WholeHandles
import Canon.Published3.LinkCobordism.HandlePieces
import Canon.Published3.LinkCobordism.Slice

/-!
# The whole cap as a handle piece

From the time `0` to the time `1` the cap adds a handle of index `0`, over the disc of radius `2`.

## Main results

* `Knot.isCirclePiece_wholeCap`: the cap is the birth of a circle.
* `Knot.isSliceAt_capCobordism`: its first slice is empty and its last one is the round unknot.
-/

open Diagram Set Published3.LinkCobordism

namespace Knot

/-- From the time `0` to the time `1` the cap is a handle piece of index `0`, and the birth of a
circle. -/
theorem isCirclePiece_wholeCap :
    IsCirclePiece capCobordism 0 1 0 2 ∧ IsHandlePiece capCobordism 0 1 0 2 0 := by
  have hout : ∀ t ≤ (1 : ℝ), ∀ x, (x, t) ∈ capCarrier → ‖vertProj x‖ < 2 := fun t ht x h => by
    have h1 : x 0 ^ 2 + x 1 ^ 2 = capProfile t := h.2
    nlinarith [norm_vertProj_sq x, capProfile_le_two ht]
  have h0 : ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ)) ∈ capCarrier :=
    (mem_capCobordism_half_iff 0).2 rfl
  have hpiece : IsHandlePiece capCobordism 0 1 0 2 0 := by
    refine ⟨two_pos, fun t ht x hx => ?_, nonempty_homeomorph_wholeCap,
      ⟨fun _ => 0, contDiff_const, fun p hp => hp.1.1⟩, _, ⟨h0, ⟨by norm_num, by norm_num⟩,
        mem_closedBall_zero_iff.2 (hout _ (by norm_num) 0 h0).le⟩, by norm_num, by norm_num,
      hasMorseIndex_cap.1, fun p' _ h => hasMorseIndex_cap.2 p' h⟩
    exact iff_of_false (fun h => hx (mem_ball_zero_iff.2 (hout t ht.2 x h)))
      fun h => hx (mem_ball_zero_iff.2 (hout 0 zero_le_one x h))
  refine ⟨Or.inl ⟨hpiece, fun x _ h => ?_⟩, hpiece⟩
  have h1 : x 0 ^ 2 + x 1 ^ 2 = capProfile 0 := h.2
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), capProfile_neg (t := 0) (by norm_num)]

/-- The first slice of the cap is empty and its last slice is the round unknot. -/
theorem isSliceAt_capCobordism :
    IsSliceAt capCobordism 0 (unlink 0) ∧ IsSliceAt capCobordism 1 unknot := by
  obtain ⟨ε, hε, h⟩ := capCobordism.bottom'
  obtain ⟨ε', hε', h'⟩ := capCobordism.top'
  have h1 : (1 : ℝ) ∈ Ioi (1 - ε') := by simpa using hε'
  exact ⟨⟨(h 0 hε).1, fun i => i.elim0⟩, (h' 1 h1).1, fun i s =>
    IsCollarOn.exists_isPositiveChart (I := Ioi (1 - ε')) h' isOpen_Ioi h1 i s⟩

end Knot
