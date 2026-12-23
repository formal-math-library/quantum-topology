import Canon.Lemmas.Links.Proofs.TensorCat.SuperSquareCocycle
import Canon.Lemmas.ModularExtension.ToricSqExtension

/-!
# The abelian 3-cocycle of the square of the toric code

The toric code is described by the abelian 3-cocycle on `ℤ/2 × ℤ/2` with trivial associator and
braiding `(-1)^(a b')`. Its square is described by `TensorCat.VecG.toricSqCocycle`, the abelian
3-cocycle on `(ℤ/2)^4` with trivial associator and braiding `(-1)^(a₁ a₂' + b c')`. This is the
external product `Published.PointedBraided.externalProduct` of the abelian 3-cocycle of the toric
code with itself.

## Main results

* `Published.Links.ToricSquareCocycle.toricSqCocycle_eq`: the two abelian 3-cocycles are equal.
-/

namespace Published.Links.ToricSquareCocycle

open TensorCat.VecG Published.PointedBraided

/-- The additive group `(ℤ/2)^4`, written multiplicatively, as the product of two copies of
`ℤ/2 × ℤ/2`: the element `(a₁, a₂, b, c)` goes to the pair `(a₁, a₂)`, `(b, c)`. -/
def pairs : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ≃*
    Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) :=
  (AddEquiv.toMultiplicative AddEquiv.prodAssoc.symm).trans
    (MulEquiv.prodMultiplicative (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2))

/-- **The square of the toric code.** The abelian 3-cocycle `TensorCat.VecG.toricSqCocycle` is the
external product `Published.PointedBraided.externalProduct` of two copies of the abelian 3-cocycle
of the toric code, read along the isomorphism `pairs` of `(ℤ/2)^4` with the product of two copies
of `ℤ/2 × ℤ/2`. -/
theorem toricSqCocycle_eq (k : Type*) [CommRing k] :
    toricSqCocycle k = SuperSquareCocycle.pullback pairs.toMonoidHom
      (externalProduct (toricCocycle k) (toricCocycle k)) := by
  refine Subtype.ext (Prod.ext (funext fun a => funext fun b => funext fun d => ?_)
    (funext fun a => funext fun b => ?_))
  · exact (mul_one (1 : kˣ)).symm
  · exact zsign_add k (a.toAdd.1 * b.toAdd.2.1) (a.toAdd.2.2.1 * b.toAdd.2.2.2)

end Published.Links.ToricSquareCocycle
