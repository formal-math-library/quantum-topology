import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorEquivalence
import Canon.Lemmas.LanglandsStatement.Whittaker.DerivedPresentation
import Canon.Lemmas.LanglandsStatement.Whittaker.ProjectionFunctor

/-!
# Homotopy invariance of de Rham cohomology along a projection, in derived categories

In characteristic zero the derived pullback along `𝔸^(n+1) → 𝔸^n` is bijective on maps from the
Weyl algebra, hence from every object of a thick envelope of it, into any complex, bounded or
not. For the structure sheaf this is the homotopy invariance of de Rham cohomology with any
coefficients, which computes global sections on a quotient of an affine space by translations.

## Main results

* `AffineDModule.homBijective_weylModule`: bijectivity on maps from the Weyl algebra.
* `AffineDModule.homBijective_structureSheaf`: bijectivity on maps from the structure sheaf.
-/

noncomputable section

open CategoryTheory

universe w u

namespace AffineDModule

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}
  [HasDerivedCategory.{w} (ModuleCat.{u} (WeylAlgebra k (Fin n)))]
  [HasDerivedCategory.{w} (ModuleCat.{u} (WeylAlgebra k (Fin (n + 1))))]

/-- The derived pullback along the projection is bijective on maps from the Weyl algebra into
every complex. -/
theorem homBijective_weylModule :
    (projectionPullback k n).mapDerivedCategory.homBijective
      ((DerivedCategory.singleFunctor _ 0).obj (weylModule k n)) :=
  DerivedCategory.map_bijective_of_presentation (projectionPullback k n) _ _
    mulRightD_zero_toPullbackWeyl shortExact_projection exists_comp_mulRightD_zero
    existsUnique_map_eq

/-- The derived pullback along the projection is bijective on maps from the structure sheaf into
every complex. -/
theorem homBijective_structureSheaf :
    (projectionPullback k n).mapDerivedCategory.homBijective
      ((DerivedCategory.singleFunctor _ 0).obj (structureSheaf k (Fin n))) :=
  structureSheaf_mem _ homBijective_weylModule

end AffineDModule

end
