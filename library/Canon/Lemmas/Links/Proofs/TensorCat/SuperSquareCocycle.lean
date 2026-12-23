import Canon.Lemmas.ModularExtension.SVecSquare
import Canon.Published.PointedBraided.ExternalProduct

/-!
# The abelian 3-cocycle of the square of super vector spaces

`TensorCat.VecG.sVecSqCocycle` is the abelian 3-cocycle on `ℤ/2 × ℤ/2` with trivial associator and
braiding `(-1)^(a a' + b b')`. It is the external product
`Published.PointedBraided.externalProduct` of the abelian 3-cocycle of super vector spaces with
itself.

## Main results

* `Published.Links.SuperSquareCocycle.sVecSqCocycle_eq`: the two abelian 3-cocycles are equal.
-/

namespace Published.Links.SuperSquareCocycle

open groupCohomology TensorCat.VecG Published.PointedBraided

/-- The abelian 3-cocycle on `H` that an abelian 3-cocycle on `G` and a homomorphism `H → G`
define. -/
def pullback {G H A : Type*} [CommGroup G] [CommGroup H] [CommGroup A] (f : H →* G)
    (ζ : mulAbelianCocycles₃ G A) : mulAbelianCocycles₃ H A :=
  ⟨(fun a b d => ζ.1.1 (f a) (f b) (f d), fun a b => ζ.1.2 (f a) (f b)), ζ.2.comp f⟩

/-- The abelian 3-cocycle `TensorCat.VecG.sVecSqCocycle` is the external product
`Published.PointedBraided.externalProduct` of two copies of the abelian 3-cocycle of super vector
spaces, read along the isomorphism of the additive group `ℤ/2 × ℤ/2`, written multiplicatively, with
the product of two groups. -/
theorem sVecSqCocycle_eq :
    sVecSqCocycle = pullback (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2)).toMonoidHom
      (externalProduct (sVecCocycle ℂ) (sVecCocycle ℂ)) := by
  refine Subtype.ext (Prod.ext (funext fun a => funext fun b => funext fun d => ?_)
    (funext fun a => funext fun b => ?_))
  · exact (mul_one (1 : ℂˣ)).symm
  · exact zsign_add ℂ (a.toAdd.1 * b.toAdd.1) (a.toAdd.2 * b.toAdd.2)

end Published.Links.SuperSquareCocycle
