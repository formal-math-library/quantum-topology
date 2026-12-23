import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.RescaledImage
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Joined
import Canon.SymplecticKhovanov.Invariant.Data

/-!
# The image of the Lagrangian submanifold of data

The image of the Lagrangian submanifold of data for the symplectic Khovanov cohomology under the
transport along their loop is joined to it over this loop.

## Main results

* `KhovanovStudies.SymplecticKhovanov.areJoined_image`
-/

open EmbeddedKahler SymplecticKhovanov Braid FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov SeidelSmith.Transport

namespace KhovanovStudies.SymplecticKhovanov

/-- **The image of the Lagrangian submanifold of data** is joined to it. -/
theorem areJoined_image {n : ℕ} (hn : 1 ≤ n) {β : BraidGroup n} (D : InvariantData n β) :
    AreJoined (fibreVolume n) (fun r => fibre n (D.loop r)) D.lagrangian D.grading
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) D.imageGrading := by
  have hl := D.isBraidLoop.1
  have h0 : level (fibreEquation n) (D.loop 0) = fibre n fun k => (D.points k : ℂ) := by
    rw [level_fibreEquation hn, hl.2.1]
  exact (areJoined_image_of_isRescaledTransport (isTameFamily_fibreEquation hn)
    (isVolumeFamily_fibreEquation hn) hl.1 (fun s hs => (hl.2.2.2 s hs).1) (U := D.transport)
    (c := D.radius) (τ := D.rescaling) (a := D.grading) (a' := D.imageGrading)
    (h0 ▸ isExactPath_of_isNested D.isNestedMatchingLagrangian)
    (by simpa only [level_fibreEquation hn] using D.isRescaledTransport)
    D.norm_sq_le_radius D.continuousOn_transportedGrading D.hasSquaredPhase
    D.transportedGrading_zero D.imageGrading_eq).congr fun r _ => level_fibreEquation hn _

end KhovanovStudies.SymplecticKhovanov
