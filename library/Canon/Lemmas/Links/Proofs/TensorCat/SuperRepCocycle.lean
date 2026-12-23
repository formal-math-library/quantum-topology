import Canon.Lemmas.Links.Proofs.TensorCat.SuperSquareCocycle
import Canon.Lemmas.ModularExtension.VecG

/-!
# The abelian 3-cocycle of super vector spaces times representations of `ℤ/2`

`TensorCat.VecG.sVecRepCocycle` is the abelian 3-cocycle on `ℤ/2 × ℤ/2` with trivial associator and
braiding `(-1)^(a a')`. It is the external product `Published.PointedBraided.externalProduct` of the
abelian 3-cocycle of super vector spaces with the trivial one on the second factor, which describes
the representations of `ℤ/2`.

## Main results

* `Published.Links.SuperRepCocycle.sVecRepCocycle_eq`: the two abelian 3-cocycles are equal.
-/

namespace Published.Links.SuperRepCocycle

open TensorCat.VecG Published.PointedBraided Published.Links.SuperSquareCocycle

/-- The abelian 3-cocycle `TensorCat.VecG.sVecRepCocycle` is the external product
`Published.PointedBraided.externalProduct` of the abelian 3-cocycle of super vector spaces and the
trivial abelian 3-cocycle on `ℤ/2`, read along the isomorphism of the additive group `ℤ/2 × ℤ/2`,
written multiplicatively, with the product of two groups. -/
theorem sVecRepCocycle_eq (k : Type*) [CommRing k] :
    sVecRepCocycle k = pullback (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2)).toMonoidHom
      (externalProduct (sVecCocycle k) 1) := by
  refine Subtype.ext (Prod.ext (funext fun a => funext fun b => funext fun d => ?_)
    (funext fun a => funext fun b => ?_))
  · exact (mul_one (1 : kˣ)).symm
  · exact (mul_one (zsign k (a.toAdd.1 * b.toAdd.1))).symm

end Published.Links.SuperRepCocycle
