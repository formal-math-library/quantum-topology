import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Kontsevich.Nu
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosedBraidSeries

/-!
# The inverse of the Kontsevich integral of the hump

`Canon.FiniteType.humpInverse` is the inverse of the Kontsevich integral of the hump among the
series of chord diagrams on a circle modulo the four-term and one-term relations. The element `ν` of
Le, Murakami and Ohtsuki is the inverse of the framed integral of the hump with framing number zero
among the series of Jacobi diagrams with support a circle. The deframing operator lifts the first
series to a series of framed chord diagrams, and `ν` is this series read as Jacobi diagrams.

## Main results

* `Published3.Links.HumpInverse.ofCircleSeries_humpInverse`: the inverse among the chord diagrams.
* `Published3.Links.HumpInverse.nu_agreement`: the agreement with the element `ν`.
-/

noncomputable section

namespace Published3.Links.HumpInverse

open Jacobi ChordDiagram Kontsevich

/-- The inverse of the integral of the hump among the series of unframed chord diagrams is the
inverse of the official integral of the hump. -/
theorem ofCircleSeries_humpInverse :
    Completed.ofCircleSeries Canon.FiniteType.humpInverse = Ring.inverse (integral hump) := by
  obtain ⟨H, ν, hH, hν⟩ := Canon.SpatialFramedLink.exists_nu
  rw [← Canon.FiniteType.eq_humpInverse hH hν, ofCircleSeries_nu hH hν]

/-- **The element `ν`.** In every degree `d` the term of `ν` is the class of the term of
`humpInverse`, lifted to the framed chord diagrams by the deframing operator and read as a chord
diagram with support a circle. -/
theorem nu_agreement (d : ℕ) :
    nu.1 d = SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ d
      (ofCompletedChordSpace ℂ
        (Space.Completed.ofCircleSeries Canon.FiniteType.humpInverse.deframe))) := by
  obtain ⟨H, ν, hH, hν⟩ := Canon.SpatialFramedLink.exists_nu
  refine (connSum_inverse_framedIntegral_eq hump 0 nu.exists_inverse.choose_spec d).trans ?_
  rw [← Canon.FiniteType.eq_humpInverse hH hν, ofCircleSeries_deframe_nu hH hν,
    LMO.modifiedIntegral.nu, ofCompletedChordSpace_ringInverse ℂ (isUnit_framedIntegral hump 0)]

end Published3.Links.HumpInverse
