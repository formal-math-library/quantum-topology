import Canon.ChordDiagram.WeightFunctional
import Canon.Lemmas.FiniteTypeBound.QuotientDimension

/-!
# The dual space of the unframed chord diagrams

The proof on the dimensions of the quotients of the Vassiliev invariants identifies the linear
functionals on the unframed chord diagrams of order `n` with the unframed weight systems of order
`n`.  This is the inverse of the official duality `ChordDiagram.weightFunctional`, over every
commutative ring and for every order.

## Main results

* `Published2.Links.WeightSystem.dualEquivUnframedWeightSystem_eq`
-/

namespace Published2.Links.WeightSystem

/-- **The two dualities agree.** For every commutative ring `R` and every order `n`, the equivalence
that sends a linear functional on the unframed chord diagrams of order `n` to its values is the
inverse of the official equivalence that extends an unframed weight system linearly. -/
theorem dualEquivUnframedWeightSystem_eq (R : Type*) [CommRing R] (n : ℕ) :
    ChordDiagram.dualEquivUnframedWeightSystem R n = (ChordDiagram.weightFunctional R n).symm :=
  LinearEquiv.ext fun _ => rfl

end Published2.Links.WeightSystem
