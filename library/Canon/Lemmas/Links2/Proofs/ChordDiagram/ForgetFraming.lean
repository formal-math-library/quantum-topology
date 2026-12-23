import Canon.Lemmas.Links2.Proofs.ChordDiagram.CircleAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CircleSeries
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedLink
import Canon.Published2.ChordSeries.Unframe

/-!
# Forgetting the framing of chord diagrams

The proofs forget the framing of finite sums of chord diagrams on a circle
(`Canon.FiniteType.CircleChordSum.unframe`) and of series
(`Canon.FiniteType.CircleChordSeries.unframe` and `Canon.FiniteType.CircleChordSeries.forget`).
These are the official projections.

## Main statements

* `Published2.Links.CircleAlgebra.unframedSumEquiv_unframe`: finite sums.
* `Published2.Links.CircleAlgebra.unframedSeriesEquiv_unframe`,
  `Published2.Links.CircleAlgebra.unframedSeriesEquiv_forget`: series.
-/

open Canon.FiniteType (Skeleton FramedChordSpace ChordSpace CircleChordSum CircleChordSeries)

namespace Published2.Links.CircleAlgebra

variable {R : Type*} [CommRing R]

/-- Forgetting the framing of finite sums of diagrams is the official projection. -/
theorem unframedSumEquiv_unframe (x : CircleChordSum R) :
    unframedSumEquiv R x.unframe = Published2.ChordSeries.unframe R 1 (sumEquiv R x) := by
  refine LinearMap.congr_fun
    (f := (unframedSumEquiv R).toLinearMap ∘ₗ CircleChordSum.unframe)
    (g := Published2.ChordSeries.unframe R 1 ∘ₗ (sumEquiv R).toLinearMap)
    (DirectSum.linearMap_ext R fun n => FramedChordSpace.linearMap_ext fun D => ?_) x
  simp only [LinearMap.comp_apply, CircleChordSum.unframe_lof, AlgEquiv.toLinearMap_apply]
  exact (unframedSumEquiv_ofDiagram R D).trans
    (congrArg (Published2.ChordSeries.unframe R 1) (sumEquiv_ofDiagram R D)).symm

/-- Forgetting the framing of series of diagrams is the official projection. -/
theorem unframedSeriesEquiv_unframe (x : CircleChordSeries R) :
    unframedSeriesEquiv R x.unframe =
      Published2.ChordSeries.unframeSeries R 1 (seriesEquiv R x) :=
  funext fun n => Subtype.ext (by
    rw [coe_unframedSeriesEquiv_apply, CircleChordSeries.component_unframe]
    exact ChordDiagram.Space.ofUnframed_ofFramed 1 n R _)

/-- The series of unframed diagrams under a series of framed ones is its official projection. -/
theorem unframedSeriesEquiv_forget (x : CircleChordSeries R) :
    unframedSeriesEquiv R x.forget = Published2.ChordSeries.unframeSeries R 1 (seriesEquiv R x) :=
  unframedSeriesEquiv_unframe x

end Published2.Links.CircleAlgebra
