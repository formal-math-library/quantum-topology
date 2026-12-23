/-
Framed paths along which the fibre angle of a thin knot does not turn.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FibreAngle
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.QuadricCurve
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Chord
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Coordinates

/-!
# Framed paths and fibre angles

The two ends of a chord have the same point of the quadric and the same direction.  So the frames
with the fibre angles as third coordinates are one frame, and some framed path has these
coordinates at its ends.

## Main result

* `KnotContact.LinkCoordinates.IsFibreAngle.exists_framedPath`
-/

open Quaternion

noncomputable section

namespace KnotContact.LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {κ : ℤ} {γ : ℝ × ℝ → ℝ}

/-- The frame with the fibre angle as third coordinate is the nearest one to that of the point of the
quadric. -/
theorem IsFibreAngle.frameAt_eq (hγ : S.IsFibreAngle κ γ) {a : ℝ × ℝ} {x : Phase}
    (hx : torusPoint K S.normal a.1 a.2 = x) (h1 : ‖x.2‖ = 1) :
    S.frameAt ![a.1, a.2, γ a] = nearestFrame (imQuat x.2) (spinorFrame
      ((quadricPoint x 0 + Complex.I * quadricPoint x 1) / (1 - quadricPoint x 2)) 1) := by
  subst hx
  obtain ⟨-, -, h2⟩ := hγ.hasCoordinates a _ rfl
  have h3 : (torusPoint K S.normal a.1 a.2).1 ≠ p := S.ne a.1
  have h4 : direction (torusPoint K S.normal a.1 a.2) = (torusPoint K S.normal a.1 a.2).2 := by
    rw [direction, h1, inv_one, one_smul]
  have h5 := h2.norm_add h3
  have h6 := (h2.resolve_left fun h => h3 h.1).2.1
  rw [← h4]
  refine ((hasCoordinates_iff h3 fun h => ?_).1 h2).2
  rw [h, neg_add_cancel, norm_zero] at h5
  linarith

/-- **Chords have framed paths with given coordinates of their ends that do not turn.** -/
theorem IsFibreAngle.exists_framedPath (hγ : S.IsFibreAngle κ γ) {c : ReebChord K} {a b : ℝ × ℝ}
    (ha : torusPoint K S.normal a.1 a.2 = c.start) (hb : torusPoint K S.normal b.1 b.2 = c.finish) :
    ∃ path : FramedPath K S.normal c, path.startCoord = a ∧ path.finishCoord = b ∧
      (path.framedChord S).turn γ = 0 := by
  obtain ⟨-, -, h1, -⟩ := c.start_mem
  have h2 := hγ.frameAt_eq ha h1
  have h3 := hγ.frameAt_eq hb h1
  rw [ReebChord.finish, quadricPoint_reebFlow h1] at h3
  have h4 := h2.trans h3.symm
  simp only [frameAt, Matrix.cons_val] at h4
  obtain ⟨path, rfl, rfl, h5⟩ := S.isTorusFrame.exists_framedPath ha hb
    (t := b.1 + b.2 + 2 * γ b - (a.1 + a.2 + 2 * γ a)) (by
      rw [sub_eq_add_neg, halfTurn_add, ← mul_assoc, ← h4, mul_assoc, ← halfTurn_add,
        add_neg_cancel, halfTurn_zero, mul_one])
  refine ⟨path, rfl, rfl, ?_⟩
  have h6 : (path.framedChord S).turn γ =
      (path.jump 0 + path.jump 1 + path.jump 2) / 2 - γ path.finishCoord -
        (0 - γ path.startCoord) := rfl
  have h7 : path.jump 0 = path.startCoord.1 - path.finishCoord.1 := rfl
  have h8 : path.jump 1 = path.startCoord.2 - path.finishCoord.2 := rfl
  rw [h6, h5, h7, h8]
  ring

end KnotContact.LinkCoordinates

end
