/-
Two versions of the map from series of chord diagrams on strands to series of Jacobi diagrams.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.StrandClassHom
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowDegreeOne
import Canon.Published2.JacobiDiagram.StrandChordSeries

/-!
# Series of chord diagrams on strands as series of Jacobi diagrams

## Main results

* `Published2.Links.Jacobi.strandSeries_eq_ofStrandChordSeries`
-/

namespace Published2.Links.Jacobi

/-- The homomorphism `SkeinStructure.NullType.strandSeries`, from formal series of chord diagrams on
strands to formal series of Jacobi diagrams on them, is
`Published2.JacobiDiagram.ofStrandChordSeries`, over every field and for every finite set of
strands. -/
theorem strandSeries_eq_ofStrandChordSeries (k : Type*) [Field k] (S : Type) [Fintype S]
    [DecidableEq S] :
    SkeinStructure.NullType.strandSeries k S = JacobiDiagram.ofStrandChordSeries k S := by
  refine AlgHom.ext fun x => GradedCompletion.ext fun d => ?_
  rw [SkeinStructure.NullType.component_strandSeries, strandClassHom_eq_ofStrandChords]
  exact (GradedCompletion.component_map _ _ _ _).symm

end Published2.Links.Jacobi
