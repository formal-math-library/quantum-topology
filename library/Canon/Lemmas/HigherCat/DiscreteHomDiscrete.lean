import Canon.HigherCat.ZeroTruncated
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.HigherCat.ToComponents

/-!
# The spaces of arrows of a simplicial space with discrete levels are discrete

For a simplicial set `N`, the space of arrows between two vertices in the 1-uple simplicial
space `discreteSpace.obj N` is a homotopy fibre of a map between discrete simplicial sets. It is
isomorphic to the discrete simplicial set on the set of edges of `N` between the two vertices;
so it is a Kan complex and homotopically discrete.

## Main results

* `HigherCat.discreteSpace.homSpaceIso`: the isomorphism with a discrete simplicial set.
* `HigherCat.discreteSpace.kanComplex_homSpace`: the space of arrows is a Kan complex.
* `HigherCat.discreteSpace.isHomotopicallyDiscrete_homSpace`: it is homotopically discrete.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace discreteSpace

variable (N : SSet.{u}) (x y : N _⦋0⦌)

/-- The space of arrows from `x` to `y` in the simplicial space with discrete levels of `N` is
isomorphic to the discrete simplicial set on the fibre over `(x, y)` of the source and target
map of the edges of `N`. -/
noncomputable def homSpaceIso :
    ((discreteSpace.obj N).homSpace x y).obj (op (zeroIndex 0)) ≅
      discrete.obj (discreteFibre (endsMap N) (endsPoint N x y)) :=
  discreteFibreIso (hasConstantPaths₂ _ _) (endsMap N) (endsPoint N x y)

/-- The space of arrows between two objects of a simplicial space with discrete levels is a Kan
complex. -/
theorem kanComplex_homSpace :
    SSet.KanComplex (((discreteSpace.obj N).homSpace x y).obj (op (zeroIndex 0))) :=
  kanComplex_of_isIso (homSpaceIso N x y).hom

/-- The space of arrows between two objects of a simplicial space with discrete levels is
homotopically discrete. -/
theorem isHomotopicallyDiscrete_homSpace :
    IsHomotopicallyDiscrete (((discreteSpace.obj N).homSpace x y).obj (op (zeroIndex 0))) :=
  (isWeakEquivalence_toComponents_iff_of_iso (homSpaceIso N x y)).2
    (isWeakEquivalence_toComponents_discrete _)

end discreteSpace

end HigherCat
