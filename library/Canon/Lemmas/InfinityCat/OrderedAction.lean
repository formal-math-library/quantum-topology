import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.OrderedActionFunctor

/-!
# The left-tensored infinity-category of an ordered monoid acting on a partial order

The projection of the action of an ordered monoid on a partial order to the bar construction is
the left action of the monoidal category `G` on the category `X`.

## Main results

* `InfinityCat.OrderedAction.isLeftTensored`: it is left tensored.
* `InfinityCat.OrderedAction.isActionFunctor_iff`: its only action functor is `g • x`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace OrderedAction

open MonoidBar

variable (G X : Type u) [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]
  [PartialOrder X] [MulAction G X] [IsOrderedSMul G X]

/-- The action of `G` on `X` is left tensored over the monoidal category `G`. -/
theorem isLeftTensored : IsLeftTensored (orderedBarProj G) (proj G X) where
  isDeltaMonoidal := isDeltaMonoidal_orderedBarProj G
  isIsofibration := isIsofibration_proj G X
  isCoCartesianFibration := OrderedElements.isCoCartesianFibration_nerveMap_π _
  isCoCartesianEdge_map := isCoCartesianEdge_proj G X
  segal k := by
    refine ⟨OrderedElements.pushMap (actFunctor G X) (lastHom.{u} k),
      OrderedElements.isAssociatedFunctor_pushMap (actFunctor G X) _, ?_⟩
    have := segal_isIso G X k
    exact @isEquivalence_of_isIso _ _ _ this (@quasicategory_fibre _ _ _
      (OrderedElements.isCoCartesianFibration_nerveMap_π (actFunctor G X)).1 _)

/-- The action is an action functor. -/
theorem isActionFunctor_smulMap : IsActionFunctor (orderedBarProj G) (proj G X) (smulMap G X) := by
  refine ⟨OrderedElements.pushMap (actFunctor G X) (endHom.{u} 0),
    OrderedElements.pushMap (actFunctor G X) (endHom.{u} 1),
    OrderedElements.isAssociatedFunctor_pushMap (actFunctor G X) _,
    OrderedElements.isAssociatedFunctor_pushMap (actFunctor G X) _, ?_⟩
  rw [← lastHom_one]
  exact (lift_smulMap G X).symm ▸ areNaturallyEquivalent_refl _

/-- The action is the only action functor. -/
theorem isActionFunctor_iff
    (T : (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ⊗
      (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u}) ⟶
        tensoredUnderlying (orderedBarProj G) (proj G X)) :
    IsActionFunctor (orderedBarProj G) (proj G X) T ↔ T = smulMap G X := by
  refine ⟨?_, fun h => h ▸ isActionFunctor_smulMap G X⟩
  rintro ⟨F, D, hF, hD, h⟩
  have hF' : F = OrderedElements.pushMap (actFunctor G X) (lastHom.{u} 1) :=
    (eq_pushMap hF).trans (by rw [lastHom_one])
  have hD' : D = OrderedElements.pushMap (actFunctor G X) (endHom.{u} 1) := eq_pushMap hD
  subst hF' hD'
  have h' := eq_of_areNaturallyEquivalent (F := actFunctor G X) (b := level.{u} 0) h
  have hS := segal_isIso G X 1
  exact (@cancel_epi _ _ _ _ _ (lift (familyMap G X 1)
    (OrderedElements.pushMap (actFunctor G X) (lastHom.{u} 1)))
      (@IsIso.epi_of_iso _ _ _ _ _ hS) _ _).1 (h'.symm.trans (lift_smulMap G X).symm)

end OrderedAction

end InfinityCat
