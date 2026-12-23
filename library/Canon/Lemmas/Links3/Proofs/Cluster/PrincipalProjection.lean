import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PrincipalLift
import Canon.Published3.Cluster.PrincipalProjection

/-!
# The canonical map from `A_prin` to the cluster Poisson variety

The proofs about Donaldson-Thomas transformations use the coordinates of the image of a point of
`A_prin`, and the embedding of the rational functions of the cluster Poisson variety.  Both are the
official ones.

## Main results

* `Published3.Links.PrincipalProjection.xLift_eq`
* `Published3.Links.PrincipalProjection.principalChart_eq`
-/

open GarsideBaxter.DonaldsonThomas

namespace Published3.Links.PrincipalProjection

variable {F I : Type*} [Field F] [Fintype I] (ε : Matrix I I ℤ)

/-- **The coordinates of the image of a point** are those of the official canonical map. -/
theorem xLift_eq (z : I ⊕ I → F) : xLift ε z = principalProjection ε z :=
  rfl

/-- **The pullback of rational functions** is the official one. -/
theorem principalChart_eq : principalChart F ε = principalPullback ε F :=
  rfl

end Published3.Links.PrincipalProjection
