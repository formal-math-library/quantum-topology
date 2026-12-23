import Canon.Bridge.Proofs.ChordDiagram.Series
import Canon.Published2.DeframedSeries

/-!
# Deframing of series of chord diagrams

The deframing of series of unframed chord diagrams on one circle that the proofs on the Kontsevich
integral use is the official deframing of series, for one circle.
-/

open Canon.FiniteType (ChordSpace CircleChordSeries UnframedCircleSeries)

namespace Published2.Links.ChordDiagram

open _root_.ChordDiagram

/-- For every series of unframed chord diagrams on the circle, with coefficients in any commutative
ring, the deframed series of the proofs is the official one. -/
theorem ofCircleSeries_deframe {R : Type*} [CommRing R] (x : UnframedCircleSeries R) :
    Space.Completed.ofCircleSeries x.deframe =
      DeframedSeries.deframe R 1 (Completed.ofCircleSeries x) := by
  refine funext fun m ↦ Subtype.ext ?_
  refine Eq.trans ?_ (Space.unframedSection_ofUnframed R (UnframedCircleSeries.component R m x)).symm
  rw [ChordSpace.deframeOnComponents_eq_deframe]
  exact congrArg (Space.ofFramed 1 m R) (CircleChordSeries.component_mk _ m)

end Published2.Links.ChordDiagram
