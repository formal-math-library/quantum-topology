import Canon.Lemmas.Links2.Proofs.ChordDiagram.CircleAlgebra
import Canon.Lemmas.Links2.Proofs.ChordDiagram.Closing
import Canon.Lemmas.Links2.Proofs.StrandChord.ChordSeries
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CircleSeries

/-!
# Closing sums and series of chord diagrams on strands to one circle

The proofs join strands into one circle in all numbers of chords at once, for finite sums and for
series of chord diagrams.  These maps are the official closing maps
`Published2.ClosingPattern.closure` and `Published2.ClosingPattern.closureSeries`, for all ways to
join the strands and all coefficients.

## Main results

* `Published2.Links.ChordClosure.sumEquiv_glueCircle`: finite sums.
* `Published2.Links.ChordClosure.seriesEquiv_glueCircle`: series.
-/

namespace Published2.Links.ChordClosure

open Canon.FiniteType (ChordSum ChordSeries CircleChordSeries FramedChordSpace Skeleton)
open Canon.FiniteType.Gluing (IsGluing)

variable {R : Type*} [CommRing R] {m : ℕ} {p : Fin 1 → List (Fin m × Bool)} (hp : IsGluing p)

/-- **Closing finite sums**: joining the strands into one circle is the official closing map. -/
theorem sumEquiv_glueCircle (x : ChordSum R m) :
    CircleAlgebra.sumEquiv R (ChordSum.glueCircle hp x) =
      ClosingPattern.closure ⟨p, hp⟩ R (StrandWords.chordSumEquiv R m x) := by
  refine LinearMap.congr_fun
    (f := (CircleAlgebra.sumEquiv R).toLinearMap ∘ₗ ChordSum.glueCircle hp)
    (g := ClosingPattern.closure ⟨p, hp⟩ R ∘ₗ (StrandWords.chordSumEquiv R m).toLinearMap)
    (DirectSum.linearMap_ext R fun n => LinearMap.ext fun y => ?_) x
  refine Eq.trans (congrArg (CircleAlgebra.sumEquiv R) (ChordSum.glueCircle_lof hp y)) ?_
  refine (DirectSum.toModule_lof R n _).trans ((ofFramed_glue R hp y).trans ?_)
  exact congrArg _ (StrandWords.chordSumHom_lof R y).symm

/-- **Closing series**: joining the strands into one circle is the official closing map. -/
theorem seriesEquiv_glueCircle (x : ChordSeries R m) :
    CircleAlgebra.seriesEquiv R (ChordSeries.glueCircle hp x) =
      ClosingPattern.closureSeries ⟨p, hp⟩ R (StrandWords.chordSeriesEquiv R m x) := by
  refine funext fun n => Subtype.ext ?_
  rw [CircleAlgebra.coe_seriesEquiv_apply, ChordSeries.component_glueCircle, ofFramed_glue,
    ← StrandWords.component_chordSeriesEquiv]
  rfl

end Published2.Links.ChordClosure
