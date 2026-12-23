import Canon.Lemmas.LieSuper.Kac.GThreeDatum
import Canon.Published2.SuperRootSystem.Distinguished

/-!
# The matrix of the Chevalley generators of `G(3)`

The generators of the Lie superalgebra `G(3)` in the proof of the classification are listed with the
matrix of their brackets. It is four times the Gram matrix of the distinguished simple roots.

## Main result

* `Published2.Links.LieSuper.matrixZ_eq`: the two matrices.
-/

namespace Published2.Links.LieSuper

/-- All entries of the matrix of the generators of `G(3)` in the proof are four times those of the
official Gram matrix of the distinguished simple roots of `G(3)`. -/
theorem matrixZ_eq (i j : Fin 3) :
    LieSuperalgebraB.GThreeDatum.matrixZ i j = 4 * SuperRootSystem.gramGThree i j := by
  decide +revert

end Published2.Links.LieSuper
