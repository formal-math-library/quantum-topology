import Canon.Lemmas.FurtherTheory.StrandClosure
import Canon.Lemmas.Links2.Proofs.StrandChord.StrandLoop
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Stabilisation

/-!
# The factor of a stabilisation

A stabilisation multiplies the series that the proofs assign to a closed braid by
`Canon.FiniteType.StrandBlocks.kinkSeries`. For every series in two variables, put on three strands,
this factor is the official composite value of the strand with one minimum and one maximum, closed
to a circle and without framing. It is also the official value of the hump, and for series with
constant term `1` it is the inverse of the official series `ν` of the unknot.

## Main results

* `Published2.Links.Kontsevich.ofCircleSeries_kinkSeries`
* `Published2.Links.Kontsevich.ofCircleSeries_kinkSeries_eq_humpValue`
* `Published2.Links.Kontsevich.ofCircleSeries_kinkSeries_mul_nu`
-/

noncomputable section

open StrandChord ChordDiagram
open FiniteTypeFoundations (QTangleDecomposition)
open Canon.FiniteType (ChordSeries onThreeStrands toChordSeries)

namespace Published2.Links.Kontsevich

variable {R : Type*} [CommRing R] [Algebra ℚ R] (Φ : Canon.FreeSeries R (Fin 2))

/-- The series `Φ(A, B)` in two variables on three strands, in the official completed algebra of
chord diagrams: `A` is the chord between the first two strands and `B` the one between the last
two. -/
def onStrands : CompletedChordAlgebra R (Fin 3) :=
  StrandWords.chordSeriesEquiv R 3 (toChordSeries (onThreeStrands Φ))

/-- **The factor of a stabilisation** is the official composite value of the strand with one minimum
and one maximum, turned upside down and closed to a circle, without framing. -/
theorem ofCircleSeries_kinkSeries :
    Completed.ofCircleSeries (Canon.FiniteType.StrandBlocks.kinkSeries Φ) =
      Space.Completed.toReduced R 1 (circleClosure R
        (CompletedChordAlgebra.glue R (fun s => (s, 0)) (fun _ => true)
          (QTangleDecomposition.zigzag.compositeValue (onStrands Φ)))) := by
  refine (StrandLoop.ofCircleSeries_glueSeries _ _).trans (congrArg _ (congrArg _ ?_))
  rw [FurtherTheory.compositeValue_zigzag]
  exact (CompletedChordAlgebra.glue_glue R (by decide) (fun _ _ h => (Prod.mk.inj h).1) _ _
    (by decide) (by decide) (by decide) (by decide) _).symm

/-- The factor of a stabilisation is the official value of the hump, without framing. -/
theorem ofCircleSeries_kinkSeries_eq_humpValue :
    Completed.ofCircleSeries (Canon.FiniteType.StrandBlocks.kinkSeries Φ) =
      Space.Completed.toReduced R 1
        (_root_.Kontsevich.ParenthesizedDiagram.humpValue (onStrands Φ)) := by
  rw [ofCircleSeries_kinkSeries, FurtherTheory.circleClosure_zigzag]

/-- The composite value of the strand with one minimum and one maximum is invertible when the series
has constant term `1`. -/
theorem isUnit_compositeValue_zigzag (hΦ : Canon.GradedCompletion.component 0 Φ = 1) :
    IsUnit (QTangleDecomposition.zigzag.compositeValue (onStrands Φ)) := by
  have h1 : ChordSeries.component R 3 0 (toChordSeries (onThreeStrands Φ)) =
      ChordSeries.component R 3 0 1 := congrArg (DirectSum.component R ℕ _ 0) (by
    rw [toChordSeries, Canon.GradedCompletion.component_map, onThreeStrands,
      Canon.FreeSeries.subst, Canon.GradedCompletion.component_extend]
    simp [hΦ, Canon.GradedCompletion.component_one])
  refine GradedCompletion.isUnit_of_component_zero_eq_one _ ?_
  rw [FurtherTheory.compositeValue_zigzag, CompletedChordAlgebra.component_glue, onStrands,
    StrandWords.component_chordSeriesEquiv, h1, ← StrandWords.component_chordSeriesEquiv, map_one,
    GradedCompletion.component_one, if_pos rfl]
  exact ChordAlgebra.glue_one (by decide) _

/-- **The factor of a stabilisation is the inverse of the official series `ν`**, turned upside down
and closed to a circle, without framing, for series with constant term `1`. -/
theorem ofCircleSeries_kinkSeries_mul_nu (hΦ : Canon.GradedCompletion.component 0 Φ = 1) :
    Completed.ofCircleSeries (Canon.FiniteType.StrandBlocks.kinkSeries Φ) *
      Space.Completed.toReduced R 1 (circleClosure R
        (CompletedChordAlgebra.glue R (fun s => (s, 0)) (fun _ => true)
          (FiniteTypeFoundations.nu (onStrands Φ)))) = 1 := by
  rw [ofCircleSeries_kinkSeries, ← Space.Completed.toReduced_mul, ← circleClosure_mul,
    ← FurtherTheory.glue_turned_mul, FiniteTypeFoundations.nu_eq,
    Ring.inverse_mul_cancel _ (isUnit_compositeValue_zigzag Φ hΦ),
    CompletedChordAlgebra.glue_one fun _ _ h => (Prod.mk.inj h).1, circleClosure_one,
    Space.Completed.toReduced_one]

end Published2.Links.Kontsevich
