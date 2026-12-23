import Canon.Lemmas.DerivedGeometry.FunctorDeRham
import Canon.Lemmas.FurtherNotions.RanRepresentations.FixedOperation.Retraction

/-!
# De Rham prestacks over one operation

A category over the operations with algebras, pulled back to one operation, may be the category of
elements of a functor of points.  Then the base change of its nerve to the chains of operations and
animated algebras, pulled back to this operation, is the de Rham prestack of the functor.

## Main definitions and results

* `FurtherNotions.withOperation ρ`: an algebra with a fixed operation.
* `FurtherNotions.elementsAt`, `FurtherNotions.isPullback_elementsAt`: the map from the de Rham prestack
  and its square.
-/

universe u

open CategoryTheory Limits SSet Opposite DerivedGeometry LanglandsStatement
  CartesianMonoidalCategory

noncomputable section

namespace FurtherNotions

variable {k : Type u} [Field k] (ρ : FactorisationOperation.{u + 1})

/-- An algebra with a fixed operation. -/
abbrev withOperation : CommAlgCat.{u} k ⥤ OperationWithAlgebra k :=
  Functor.prod' ((Functor.const _).obj ρ) (𝟭 _)

/-- The chains of animated algebras with a fixed operation. -/
theorem atOperation_reducedChains :
    atOperation ρ ≫ reducedChains (k := k) =
      animatedAlgebras.reducedPiZero k ≫ nerveMap (withOperation ρ) := by
  ext d z
  rfl

theorem withOperation_obj_injective : Function.Injective (withOperation (k := k) ρ).obj :=
  fun _ _ h => congrArg Prod.snd h

instance : (withOperation (k := k) ρ).Faithful where
  map_injective h := congrArg Prod.snd h

variable {ρ} {F : CommAlgCat.{u} k ⥤ Type u} {E : Type (u + 1)} [Category.{u} E]
  {p : E ⥤ OperationWithAlgebra k} {L : F.Elements ⥤ E}
  (h : L ⋙ p = CategoryOfElements.π F ⋙ withOperation ρ)

/-- The de Rham prestack of a functor over the operation. -/
def elementsAt :
    ((functorDeRham k).obj F).points ⟶ pullback (reducedChains (k := k)) (nerveMap p) :=
  pullback.lift (((functorDeRham k).obj F).proj ≫ atOperation ρ)
    (((DerivedGeometry.fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
      (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _) ≫ nerveMap L) (by
    have e : nerveMap L ≫ nerveMap p =
        (ClassicalPrestack.ofFunctor F).pointsProjection ≫ nerveMap (withOperation ρ) :=
      congrArg nerveMap h
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (atOperation_reducedChains ρ)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e)).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (withOperation ρ))
      (isPullback_fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
        (animatedAlgebras.reducedPiZero k)).w.symm).trans (Category.assoc _ _ _)))

/-- It is the base change to the operation. -/
theorem isPullback_elementsAt (hn : IsPullback (nerveMap L) (nerveMap (CategoryOfElements.π F))
      (nerveMap p) (nerveMap (withOperation ρ))) :
    IsPullback (elementsAt h) ((functorDeRham k).obj F).proj
      (pullback.fst (reducedChains (k := k)) (nerveMap p)) (atOperation ρ) := by
  refine IsPullback.of_right (h₁₂ := pullback.snd (reducedChains (k := k)) (nerveMap p))
    (v₁₃ := nerveMap p) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (reducedChains (k := k)) (nerveMap p)).flip
  rw [elementsAt, pullback.lift_snd, atOperation_reducedChains]
  exact (isPullback_fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
    (animatedAlgebras.reducedPiZero k)).paste_horiz hn

end FurtherNotions

end
