import Canon.Lemmas.Jacobi.Strands.ChordImage
import Canon.Published3.Jacobi.ChordSeries

/-!
# Series of Jacobi diagrams over the real numbers, expanded into chord diagrams

## Main results

* `Published3.Links.ChordImage.chordImage_eq`: the map `Jacobi.Strands.chordImage` is the official
  expansion into chord diagrams, with coefficients taken from the real numbers to a real algebra.
-/

namespace Published3.Links.ChordImage

open Jacobi StrandChord StrandResolution

/-- **The expansions into chord diagrams agree.** -/
theorem chordImage_eq (k : Type*) [CommRing k] [Algebra ℝ k] (X : Type) [Fintype X]
    [DecidableEq X] : Strands.chordImage k X = chordExpansion X (algebraMap ℝ k) := by
  refine RingHom.ext fun x => congrArg (CompletedChordAlgebra.baseChange (algebraMap ℝ k)) ?_
  refine GradedCompletion.ext fun d => ?_
  refine (component_completedDownEquiv_symm ..).trans ?_
  refine Eq.trans ?_ (GradedCompletion.component_map _ _ d x).symm
  refine ((AlgEquiv.symm_apply_eq _).2 ?_).symm
  rw [AlgEquiv.coe_ofBijective, chordsAsJacobi_apply]
  exact ((downEquiv ℝ X).apply_symm_apply _).symm

end Published3.Links.ChordImage
