import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor

/-!
# The functor on colours is braided

A map of categories of operators gives a braided monoidal functor of the symmetric monoidal
categories of objects over `{*, 1}`: the comparison of tensor products commutes with the exchange
of the factors.

## Main results

* `InfinityCat.Operators.tensorComparison_swap`: the compatibility, with the `Functor.Braided`
  instance.
-/

universe w u u' v v'

open CategoryTheory MonoidalCategory

namespace InfinityCat

namespace Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  {E' : Type u'} [Category.{v'} E'] {P' : E' ⥤ FinPtd.{w}}
  (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P') (R : OperatorMap P P')

/-- The comparison of tensor products commutes with the exchange of factors. -/
theorem tensorComparison_swap (x y : Colours hP) :
    (tensorComparison hP hP' R x y).hom ≫ (colourFunctor hP hP' R).map (swapIso hP x y).hom =
      (swapIso hP' (R.colour x) (R.colour y)).hom ≫ (tensorComparison hP hP' R y x).hom := by
  refine colourHom_ext (isUniversalArrow_pairing hP hP' R x y) ?_
  refine (combine_tensorComparison_assoc hP hP' R _ _ (disjoint_pairProj hP x y) _).trans ?_
  refine ((R.functor.map_comp _ _).symm.trans
    (congrArg R.functor.map (combine_swap hP _ _ (disjoint_pairProj hP x y)))).trans ?_
  refine Eq.trans ?_ (combine_swap_assoc hP' _ _ _ _).symm
  exact (combine_tensorComparison hP hP' R _ _ (disjoint_pairProj hP x y).symm).symm

noncomputable instance : (colourFunctor hP hP' R).Braided where
  braided x y := tensorComparison_swap hP hP' R x y

end Operators

end InfinityCat
