/-
Powers of simplicial spaces by simplicial sets.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Basic

/-!
# Powers of simplicial spaces

The proofs use the power `X^P` of a simplicial space `X` by a simplicial set `P`, the exponential by
the simplicial space with the discrete levels `P_n`.  It is the enriched hom of simplicial spaces of
Mathlib, with the same universal property.

## Main results

* `Published3.Links.SegalPower.powerIso`: the isomorphism.
* `Published3.Links.SegalPower.curry_comp_powerIso_hom`: its compatibility with currying.
-/

open CategoryTheory MonoidalCategory Enriched.FunctorCategory
open scoped MonoidalClosed

universe u

noncomputable section

namespace Published3.Links.SegalPower

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable (P : SSet.{u}) (X : Canon.SimplicialSpace.{u})

/-- **The power** of a simplicial space by a simplicial set is the enriched hom out of the discrete
simplicial space. -/
def powerIso : X.power P ≅ functorEnrichedHom SSet.{u} (Canon.discreteSpace P) X :=
  ((ihom.adjunction (Canon.discreteSpace P)).rightAdjointUniq
    (MonoidalClosed.FunctorCategory.adj (Canon.discreteSpace P))).app X

/-- The isomorphism carries the map into the power that belongs to a map out of a product to the
one into the enriched hom. -/
theorem curry_comp_powerIso_hom {Y : Canon.SimplicialSpace.{u}}
    (f : Canon.discreteSpace P ⊗ Y ⟶ X) :
    MonoidalClosed.curry f ≫ (powerIso P X).hom = MonoidalClosed.FunctorCategory.homEquiv f := by
  let adj := MonoidalClosed.FunctorCategory.adj (Canon.discreteSpace P)
  have h : adj.homEquiv Y X f = MonoidalClosed.FunctorCategory.homEquiv f :=
    DFunLike.congr_fun (congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) Y) X) f
  refine Eq.trans ((adj.homEquiv Y X).symm.injective
    ((adj.homEquiv_naturality_left_symm (MonoidalClosed.curry f) (powerIso P X).hom).trans ?_)) h
  refine Eq.trans (congrArg (_ ≫ ·) (Adjunction.homEquiv_symm_rightAdjointUniq_hom_app _ adj X)) ?_
  exact (MonoidalClosed.uncurry_eq _).symm.trans
    ((MonoidalClosed.uncurry_curry f).trans ((adj.homEquiv Y X).symm_apply_apply f).symm)

end Published3.Links.SegalPower
