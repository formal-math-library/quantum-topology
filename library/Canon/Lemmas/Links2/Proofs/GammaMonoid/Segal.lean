/-
The Segal isomorphism of a simplicial commutative monoid in the proofs and the official one.
-/
import Canon.HigherCat.Duals.Witnesses.PicardSpace
import Canon.Lemmas.Links2.Proofs.GammaMonoid.Discrete
import Canon.Published2.SimplicialMonoid.Segal

/-!
# The Segal isomorphism of a simplicial commutative monoid

In the proofs the simplicial set of the `m`-tuples of simplices of a simplicial commutative monoid
is a product of `m` copies of the simplicial set of the 1-tuples.  The isomorphism with the product
that this gives is the official Segal isomorphism.
-/

open CategoryTheory Limits

namespace Published2.Links.GammaMonoid

universe u

/-- **The Segal isomorphisms agree**: for every simplicial commutative monoid `N` and every number
`m`, the isomorphism between the `m`-tuples and the product of `m` copies of the 1-tuples that
`HigherCat.gammaSpace.tuplesIsLimit` gives is the official one. -/
theorem segalIso_eq (N : SimplicialObject AddCommMonCat.{u}) (m : ℕ) :
    Published2.SimplicialMonoid.segalIso N m =
      (HigherCat.gammaSpace.tuplesIsLimit N m).conePointUniqueUpToIso (limit.isLimit _) := by
  refine Iso.ext (Pi.hom_ext _ _ fun β => (Pi.lift_π _ _).trans ?_)
  refine Eq.trans ?_ (IsLimit.conePointUniqueUpToIso_hom_comp
    (HigherCat.gammaSpace.tuplesIsLimit N m) (limit.isLimit _) ⟨β⟩).symm
  ext k a
  exact congrFun (sum_eq_gammaPush (HigherCat.SegalGamma.segalMorphism m β).hom.toFun) a

end Published2.Links.GammaMonoid
