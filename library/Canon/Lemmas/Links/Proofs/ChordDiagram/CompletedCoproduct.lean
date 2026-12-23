import Canon.Lemmas.StrandChord.GroupLikeSeries
import Canon.Published.ChordDiagram.CompletedCoproduct

/-!
# The coproduct of the completed algebra of chord diagrams in two versions

The coproduct of the algebra `A` of chord diagrams on strands, applied to each term of a formal
series of diagrams, gives a formal series in `A ⊗ A`. The library has this map as
`StrandChord.CompletedChordAlgebra.comulSeries`, with values in the algebra of all series in
`A ⊗ A`, and as `Published.ChordDiagram.completedComul`, with values in the completed tensor square,
the series whose term of degree `d` lies in the sum of the `A_i ⊗ A_j` with `i + j = d`. The first
map is the second followed by the inclusion of the completed tensor square in all series.

## Main definitions and results

* `Published.Links.CompletedCoproduct.inclusion`: the inclusion of the completed tensor square.
* `Published.Links.CompletedCoproduct.comulSeries_eq`: the comparison of the two maps.
-/

open scoped TensorProduct
open StatementNotions StrandChord ChordAlgebra

noncomputable section

namespace Published.Links.CompletedCoproduct

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- The inclusion of the completed tensor square `Â ⊗̂ Â` of the algebra `A` of chord diagrams in the
algebra of all formal series with terms in `A ⊗ A`. -/
def inclusion : GradedCompletion (tensorFiltration (degreePart R ι) (degreePart R ι)) →ₐ[R]
    GradedCompletion (fun _ : ℕ => (⊤ : Submodule R (ChordAlgebra R ι ⊗[R] ChordAlgebra R ι))) :=
  Subalgebra.inclusion fun _ _ _ => Submodule.mem_top

/-- The inclusion of the completed tensor square is injective. -/
theorem inclusion_injective : Function.Injective (inclusion R ι) :=
  Subalgebra.inclusion_injective _

/-- The coproduct `StrandChord.CompletedChordAlgebra.comulSeries` of the completed algebra of chord
diagrams is the coproduct `Published.ChordDiagram.completedComul`, followed by the inclusion of the
completed tensor square in the algebra of all formal series in the tensor square. -/
theorem comulSeries_eq (X : CompletedChordAlgebra R ι) :
    CompletedChordAlgebra.comulSeries R ι X =
      inclusion R ι (Published.ChordDiagram.completedComul R ι X) := by
  refine GradedCompletion.ext fun d => ?_
  rw [CompletedChordAlgebra.comulSeries, GradedCompletion.component_map]
  exact (GradedCompletion.component_mapL (comul R ι)
    (fun _ _ hx => Published.ChordDiagram.comul_mem_tensorFiltration hx) d X).symm

end Published.Links.CompletedCoproduct
