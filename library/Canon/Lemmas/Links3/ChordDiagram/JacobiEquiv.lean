/-
The maps from chord diagrams to Jacobi diagrams on strands.
-/
import Canon.Published2.ChordsAsJacobi
import Canon.Published2.JacobiDiagram.StrandChords
import Canon.Published3.ChordDiagram.JacobiEquiv

/-!
# The maps from chord diagrams to Jacobi diagrams on strands

## Main statements

* `Published3.ChordDiagram.jacobiEquiv_eq_ofStrandChords`: the isomorphism of algebras and the
  homomorphism of algebras are the same map;
* `Published3.ChordDiagram.jacobiEquiv_reverseStrands_eq_spaceMap`: after the reversal of all
  strands it is the linear map that reads the strands upwards.
-/

open Jacobi Published2 StrandChord

namespace Published3.ChordDiagram

variable (k : Type*) [CommRing k] (X : Type) [Fintype X] [DecidableEq X]

/-- The isomorphism and the homomorphism from chord diagrams to Jacobi diagrams on strands are the
same map. -/
theorem jacobiEquiv_eq_ofStrandChords :
    (jacobiEquiv k X).toAlgHom = JacobiDiagram.ofStrandChords k X := rfl

variable {X}

/-- After the reversal of all strands the isomorphism is the linear map that reads every strand of
a chord diagram upwards. -/
theorem jacobiEquiv_reverseStrands_eq_spaceMap (a : ChordAlgebra k X) :
    jacobiEquiv k X (reverseStrands k X a) = ChordsAsJacobi.spaceMap k (fun _ => false) a :=
  congrArg (ChordsAsJacobi.spaceMap k fun _ => false) (StrandResolution.turnAll_turnAll a)

end Published3.ChordDiagram
