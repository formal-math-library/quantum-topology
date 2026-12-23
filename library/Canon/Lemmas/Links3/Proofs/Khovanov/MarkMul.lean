import Canon.Khovanov.BasepointAction
import Canon.Lemmas.Khovanov.Thin.MarkMul

/-!
# Multiplication by `x` at a marked arc

The proofs about thin links use `KhovanovB.markMul`, multiplication by `x` at an arc of the
diagram. It is the official action `KhovanovB.basepointMap` of a marked point on the chains.
-/

open Diagram KhovanovB

namespace Published3.Links

/-- **Multiplication by `x` at a marked arc.** The map of the proofs is the official one, over every
commutative ring. -/
theorem markMul_eq_basepointMap (R : Type*) [CommRing R] (D : PD) (a : D.Edge) :
    markMul R D a = basepointMap R D a :=
  LinearMap.ext fun f => funext fun y => by rw [markMul_apply, basepointMap_apply]

end Published3.Links
