import Canon.Lemmas.StrandChord.GroupLikeSeries

/-!
# The coproduct of chord diagrams as a linear map and as a map of algebras

The coproduct of the algebra of chord diagrams on strands is the linear map
`StrandChord.ChordAlgebra.comul`. It is multiplicative, and
`StrandChord.CompletedChordAlgebra.comulHom` is the same map as a homomorphism of algebras.

## Main results

* `Published.Links.ChordCoproduct.toLinearMap_comulHom`: the two maps are equal.
* `Published.Links.ChordCoproduct.comulHom_of`: the value of the homomorphism on a diagram.
-/

open StrandChord
open scoped TensorProduct

namespace Published.Links.ChordCoproduct

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]

/-- **The two coproducts of chord diagrams agree.** The homomorphism of algebras
`StrandChord.CompletedChordAlgebra.comulHom` has the coproduct `StrandChord.ChordAlgebra.comul` as
its linear map. -/
theorem toLinearMap_comulHom :
    (CompletedChordAlgebra.comulHom R (ι := ι)).toLinearMap = ChordAlgebra.comul R ι :=
  rfl

/-- The homomorphism `StrandChord.CompletedChordAlgebra.comulHom` sends the class of a diagram to
the sum, over the ways to divide its chords into two parts, of the tensors of the classes of the
two parts. -/
theorem comulHom_of (D : Diagram ι) :
    CompletedChordAlgebra.comulHom R (ChordAlgebra.of R ι D) =
      ∑ C ∈ D.chords.powerset, ChordAlgebra.of R ι (Diagram.ofRaw C) ⊗ₜ[R]
        ChordAlgebra.of R ι (Diagram.ofRaw (D.chords \ C)) :=
  ChordAlgebra.comul_of R ι D

end Published.Links.ChordCoproduct
