/-
The monad of an adjunction and its comparison functor.
-/
import Canon.Lemmas.InfinityCat.Monadicity.PairComparison

/-!
# The monad of an adjunction

Composition with a functor `G` that has a left adjoint `F` has the counit, followed by `G`, as a
final object over `G`.  The final compatible pair that it gives yields a monad with endofunctor
the composite of `F` and `G`, and a comparison functor into its modules that lies strictly over
`G`.

## Main definitions and results

* `InfinityCat.Adjunction.monad`: the monad.
* `InfinityCat.Adjunction.comparison`: the comparison functor.
* `InfinityCat.Adjunction.comparison_forget`, `InfinityCat.Adjunction.monadEndofunctor_monad`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.Adjunction

open Monadicity

attribute [local instance] Adjunction.quasicategory_obj

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- There is a final compatible pair over the counit followed by `G`. -/
theorem exists_finalPair (adj : InfinityCat.Adjunction F G) :
    ∃ e : (compatiblePairs (functorsOverBase G.hom) : SSet.{u}) _⦋0⦌, IsStronglyFinal e ∧
      (pairsToComma G.hom).app _ e =
        (adj.precomposition C).counitObject (homVertexEquiv D.obj C.obj G.hom) :=
  exists_isStronglyFinal_pair G.hom
    (w := (adj.precomposition C).counitObject (homVertexEquiv D.obj C.obj G.hom))
    ((adj.precomposition C).isStronglyFinal_counitObject _)

/-- A final compatible pair over the counit followed by `G`. -/
def finalPair (adj : InfinityCat.Adjunction F G) :
    (compatiblePairs (functorsOverBase G.hom) : SSet.{u}) _⦋0⦌ :=
  adj.exists_finalPair.choose

/-- The pair is final. -/
theorem isStronglyFinal_finalPair (adj : InfinityCat.Adjunction F G) :
    IsStronglyFinal adj.finalPair :=
  adj.exists_finalPair.choose_spec.1

/-- The pair lies over the counit followed by `G`. -/
theorem pairsToComma_finalPair (adj : InfinityCat.Adjunction F G) :
    (pairsToComma G.hom).app _ adj.finalPair =
      (adj.precomposition C).counitObject (homVertexEquiv D.obj C.obj G.hom) :=
  adj.exists_finalPair.choose_spec.2

/-- The endofunctor of the final pair is the composite of `F` and `G`. -/
theorem finalPair_endofunctor (adj : InfinityCat.Adjunction F G) :
    adj.finalPair.1.1 = homVertexEquiv C.obj C.obj (F.hom ≫ G.hom) := by
  refine (congrArg (fun φ : _ ⟶ (ihom C.obj).obj C.obj => φ.app _ adj.finalPair)
    (pairsToComma_base G.hom)).symm.trans ?_
  refine (congrArg ((overObjects.base _ _).app _) adj.pairsToComma_finalPair).trans ?_
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (overObjects.mk_base _ _ _ _)).trans (SSet.yonedaEquiv_const _))

/-- The monad of an adjunction. -/
def monad (adj : InfinityCat.Adjunction F G) : (monads C.obj) _⦋0⦌ :=
  pairMonad adj.isStronglyFinal_finalPair (isStronglyFinal_functorsOverSelf G.hom)

/-- The comparison functor into the modules over the monad of an adjunction. -/
def comparison (adj : InfinityCat.Adjunction F G) : D.obj ⟶ monadModules C.obj adj.monad :=
  pairComparison adj.isStronglyFinal_finalPair (isStronglyFinal_functorsOverSelf G.hom)

/-- The comparison lies over `G`. -/
theorem comparison_forget (adj : InfinityCat.Adjunction F G) :
    adj.comparison ≫ monadModulesForget C.obj adj.monad = G.hom :=
  pairComparison_forget _ _ (functorsOverBase_self G.hom)

/-- The endofunctor of the monad is the composite of `F` and `G`. -/
theorem monadEndofunctor_monad (adj : InfinityCat.Adjunction F G) :
    monadEndofunctor C.obj adj.monad = F.hom ≫ G.hom := by
  rw [monad, monadEndofunctor_pairMonad, finalPair_endofunctor, Equiv.symm_apply_apply]

end InfinityCat.Adjunction
