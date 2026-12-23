/-
The gluing of two solid tori to the product of a circle and a 2-sphere in the proofs.
-/
import Canon.Lemmas.Links2.Proofs.LensSpace.GluingMatrix
import Canon.Other.Proofs.Lemmas.Manifold.CircleSphereTori
import Canon.Published2.LensSpace.CircleSphere

/-!
# The gluing of two solid tori to `S¹ × S²`

The gluing data `Canon.CircleSurgery.zeroGluing` of the proofs are the entries of the official
gluing matrix `Published2.LensSpace.circleSphereGluing`.

## Main statement

* `Published2.Links.LensSpace.gluingMatrixEquiv_zeroGluing`
-/

namespace Published2.Links.LensSpace

/-- The gluing data of `S¹ × S²` in the proofs are the official gluing matrix of `S¹ × S²`. -/
theorem gluingMatrixEquiv_zeroGluing :
    gluingMatrixEquiv Canon.CircleSurgery.zeroGluing =
      Published2.LensSpace.circleSphereGluing := rfl

end Published2.Links.LensSpace
