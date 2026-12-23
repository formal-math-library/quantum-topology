/-
Strands directed upwards and circles: an isomorphism of algebras of chord diagrams.
-/
import Canon.Lemmas.FurtherTheory.StrandClosure

/-!
# Closing a strand to a circle

Chord diagrams on a strand that runs upwards, closed to an oriented circle, are the chord diagrams
on the circle; stacking becomes the connected sum.  The inverse cuts the circle open.

## Main definitions

* `StrandChord.closeStrand`: the isomorphism.
-/

noncomputable section

namespace StrandChord

open ChordDiagram FurtherTheory
open StrandChord.CompletedChordAlgebra (glue)

variable (R : Type*) [CommRing R]

/-- **Series of chord diagrams on a strand directed upwards, closed to series on a circle** that
runs along the strand: an isomorphism of algebras.  Its inverse cuts the circle open.  The strand is
turned over, as `StrandChord.circleClosure` reads strands downwards. -/
def closeStrand : CompletedChordAlgebra R (Fin 1) ≃* Space.Completed R 1 where
  __ := Equiv.ofBijective
    (fun z : CompletedChordAlgebra R (Fin 1) =>
      circleClosure R (glue R (fun s => (s, 0)) (fun _ => true) z))
    (bijective_circleClosure.comp (Function.Involutive.bijective glue_turned_turned))
  map_mul' y z := by
    show circleClosure R (glue R _ _ (y * z)) = _
    rw [glue_turned_mul, circleClosure_mul, mul_comm]
    rfl

/-- Closing a strand closes it after turning it over. -/
theorem closeStrand_apply (z : CompletedChordAlgebra R (Fin 1)) :
    closeStrand R z = circleClosure R (glue R (fun s => (s, 0)) (fun _ => true) z) := rfl

end StrandChord

end
