/-
The frames of the cylinders over the chords of a link.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LinkChords
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CountData
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Link

/-!
# Frames of cylinders

The cylinders over the chords of a link, in both directions, are the ends of its discs.  Frames of
the chords are frames of these cylinders.

## Main definition

* `KnotContact.CountData.cylinderFraming`: the framed chords of the cylinders.
-/

open Set

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space}

/-- The framed chord of a cylinder in the coordinates of the half plane. -/
theorem LinkCoordinates.FramedChord.IsOver.curve_eq {S : LinkCoordinates K p} {e : S.FramedChord}
    {U : ℂ → Phase} (h : e.IsOver U) {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    (U (halfLog z)).2 ≠ 0 ∧ unitCovector (U (halfLog z)) = e.curve z.arg := by
  rw [halfLog_eq_log hz h0, ← Complex.log_im]
  exact h _ ⟨(Complex.log_im z).symm ▸ Complex.arg_nonneg_iff.2 hz,
    (Complex.log_im z).symm ▸ Complex.arg_le_pi z⟩

namespace CountData

variable {X : Type} (M : CountData K p X)

/-- The framed chord of a cylinder over a chord, in one of its two directions. -/
def cylinderFraming (c : Chord (conormalCone K ∪ fibreCone p) × Bool) : M.coordinates.FramedChord :=
  bif c.2 then (M.framing (Chord.linkEquiv.symm c.1)).reverse else
    M.framing (Chord.linkEquiv.symm c.1)

variable {M}

theorem isExact_cylinderFraming (h : ∀ c, (M.framing c).IsExact) (c) :
    (M.cylinderFraming c).IsExact := by
  obtain ⟨c, _ | _⟩ := c
  exacts [h _, fun t ht => h _ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]

theorem isOver_cylinderFraming (h : ∀ c, (M.framing c).IsOver (c.cylinder false)) (c) :
    (M.cylinderFraming c).IsOver (stripCylinder c) := by
  obtain ⟨c, _ | _⟩ := c
  exacts [h _, (h _).reverse]

end CountData

end KnotContact

end
