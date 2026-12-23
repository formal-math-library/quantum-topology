/-
The homomorphism from chord diagrams on strands to Jacobi diagrams, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.StrandClass
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Product
import Canon.Published2.JacobiDiagram.StrandChords

/-!
# The homomorphism from chord diagrams to Jacobi diagrams on strands

The homomorphism `SkeinStructure.LoopExpansion.strandClassHom` of the proofs and the official
`Published2.JacobiDiagram.ofStrandChords` both read a chord diagram on strands downwards.  They are
equal.
-/

namespace Published2.Links.Jacobi

/-- **The homomorphisms agree**: the homomorphism of the proofs from the algebra of chord diagrams
on strands to the algebra of Jacobi diagrams on these strands is the official one. -/
theorem strandClassHom_eq_ofStrandChords (k : Type*) [CommRing k] (X : Type) [Fintype X]
    [DecidableEq X] :
    SkeinStructure.LoopExpansion.strandClassHom k X = JacobiDiagram.ofStrandChords k X :=
  AlgHom.ext fun x => strandClass_eq_spaceMap k (fun _ => false) x

end Published2.Links.Jacobi
