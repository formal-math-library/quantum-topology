import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.StandardForms.AssociatorIndependence

/-!
# Connected sums of series of chord diagrams

Series of framed chord diagrams on circles are, in some proofs, sequences of classes of diagrams
with a given number of chords, and, officially, elements of a graded completion.  Both form the same
module, and for one circle the same algebra.  Under this identification the connected sum with a
series at one circle and the connected sums at all components of a framed link are the official
ones.

## Main results

* `Published3.Links.ConnectedSums.seriesEquiv`, `Published3.Links.ConnectedSums.circleEquiv`
* `Published3.Links.ConnectedSums.connectSumAt_agreement`
* `Published3.Links.ConnectedSums.toReduced_connectSumAt_agreement`
* `Published3.Links.ConnectedSums.actOnComponents_agreement`
-/

noncomputable section

open ChordDiagram
open Canon.FiniteType (Skeleton FramedChordSpace CircleChordSeries)

namespace Published3.Links.ConnectedSums

variable {k : ℕ} (R : Type*) [CommRing R]

/-- The two modules of series of framed chord diagrams on `k` circles. -/
def seriesEquiv (k : ℕ) :
    (∀ m, FramedChordSpace R (Skeleton.circles k) m) ≃ₗ[R] Space.Completed R k :=
  LinearEquiv.piCongrRight fun m => (Space.degreeEquiv k m R).symm

/-- The two modules of series of framed chord diagrams on one circle. -/
def circleLinearEquiv : CircleChordSeries R ≃ₗ[R] Space.Completed R 1 :=
  (LinearEquiv.ofBijective (LinearMap.pi (CircleChordSeries.component R))
    ⟨fun _ _ h => CircleChordSeries.ext fun n => congrFun h n,
      fun a => ⟨CircleChordSeries.mk a, funext (CircleChordSeries.component_mk a)⟩⟩).trans
    (seriesEquiv R 1)

/-- The two algebras of series of framed chord diagrams on a circle. -/
def circleEquiv : CircleChordSeries R ≃ₐ[R] Space.Completed R 1 :=
  AlgEquiv.ofLinearEquiv (circleLinearEquiv R) Space.Completed.ofCircleSeries_one
    Space.Completed.ofCircleSeries_mul

variable {R}

/-- **The connected sum with a series at one circle.** -/
theorem connectSumAt_agreement (c : Fin k) (z : CircleChordSeries R)
    (Y : ∀ m, FramedChordSpace R (Skeleton.circles k) m) :
    seriesEquiv R k (CircleChordSeries.connectSumAt (.inl c) z Y) =
      Space.Completed.connectedSum c (circleEquiv R z) (seriesEquiv R k Y) :=
  Space.Completed.ofFramedTerms_connectSumAt c z Y

/-- Modulo diagrams with an isolated chord, the connected sum with a series at one circle is the
official one of series of unframed chord diagrams. -/
theorem toReduced_connectSumAt_agreement (c : Fin k) (z : CircleChordSeries R)
    (Y : ∀ m, FramedChordSpace R (Skeleton.circles k) m) :
    Space.Completed.toReduced R k
        (seriesEquiv R k (CircleChordSeries.connectSumAt (.inl c) z Y)) =
      Completed.connectedSum c (Space.Completed.toReduced R 1 (circleEquiv R z))
        (Space.Completed.toReduced R k (seriesEquiv R k Y)) := by
  rw [connectSumAt_agreement, Space.Completed.toReduced_connectedSum]

/-- **The connected sums with series at all components of a framed link.** -/
theorem actOnComponents_agreement (F : Canon.SpatialFramedLink)
    (z : Fin F.numComponents → CircleChordSeries ℂ)
    (Y : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m) :
    seriesEquiv ℂ F.numComponents (F.actOnComponents z Y) =
      StandardForms.AssociatorIndependence.connectedSumEach (fun i => circleEquiv ℂ (z i))
        (seriesEquiv ℂ F.numComponents Y) :=
  Space.Completed.ofFramedTerms_foldr z (List.finRange F.numComponents) Y

end Published3.Links.ConnectedSums
