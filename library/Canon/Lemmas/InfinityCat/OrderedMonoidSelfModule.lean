import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain
import Canon.Lemmas.InfinityCat.ModuleUnit.TransformationArrows
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.OrderedElementsLift
import Canon.Lemmas.InfinityCat.OrderedMonoidModule

/-!
# An ordered commutative monoid and its self-module

An ordered commutative monoid is a module over itself in two ways: through the families with a
marked element, and as the self-module of its monoidal poset.  The first maps to the second.

## Main results

* `InfinityCat.OrderedMonoidModule.exists_toSelfModule`: the map.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace OrderedMonoidModule

variable {G : Type u} [CommMonoid G] [PartialOrder G] [MulLeftMono G]

/-- A family with a marked element, read as a family with one more element. -/
def withMarked : OrderedElements (actionFunctor G) ⥤ OrderedElements (monoidFunctor G) :=
  OrderedElements.lift _ (OrderedElements.π _ ⋙ MarkedFin.withMarked) (fun x => x.val) fun f => f.2

/-- The morphisms that forget the marked element. -/
def forgetMarked : withMarked (G := G) ⟶ OrderedElementsModule.toOrdered (forgetMap G) where
  app x := ⟨MarkedFin.forgetMarked.app x.base, le_rfl⟩
  naturality _ _ f := Subtype.ext (MarkedFin.forgetMarked.naturality f.1)

/-- The morphisms that forget the marked element lie over forgetting the marked point. -/
theorem transformationArrow_forgetMarked_comp :
    transformationArrow (forgetMarked (G := G)) ≫ (ihom (Δ[1] : SSet.{u})).map (proj G) =
      toBase G ≫ NMarked.forgetMarkedArrow := by
  refine (MonoidalClosed.curry_natural_right _ _).symm.trans
    (Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_left _ _))
  refine (Category.assoc _ _ _).trans (congrArg (lift (snd _ _) (fst _ _) ≫ ·)
    ((nerveHomotopy_whiskerRight forgetMarked (OrderedElements.π (monoidFunctor G))).trans
      (nerveMap_whiskerRight_nerveHomotopy (OrderedElements.π (actionFunctor G))
        MarkedFin.forgetMarked).symm))

/-- An ordered monoid as a module over itself maps to the self-module of its monoidal poset: a
family `(c, x)` goes to the edge from `(c, x)` to `c` that forgets the marked entry. -/
theorem exists_toSelfModule :
    ∃ f : nerve (OrderedElements (actionFunctor G)) ⟶ selfModule (proj G),
      f ≫ selfModule.toBase (proj G) = toBase G ∧
      f ≫ selfModule.toAlgebra (proj G) = toAlgebra G ∧
      (∀ e, IsCoCartesianEdge (toBase G) e →
        IsCoCartesianEdge (selfModule.toBase (proj G)) (f.app _ e)) ∧
      f ≫ selfModule.arrow (proj G) ≫ arrowEnd _ 0 = nerveMap withMarked := by
  have hmem : Subcomplex.range (transformationArrow (forgetMarked (G := G))) ≤
      coCartesianArrows (proj G) :=
    range_le_fullSubcomplex _ fun k => by
      obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective k
      refine (congrArg (IsCoCartesianEdge (proj G)) ?_).mpr
        ((OrderedElements.isCoCartesianEdge_iff _ (forgetMarked.app x)).2 rfl)
      exact ihomEdge_curry_nerveHomotopy forgetMarked x
  let f : nerve (OrderedElements (actionFunctor G)) ⟶ selfModule (proj G) :=
    pullback.lift (Subcomplex.lift _ hmem) (toBase G) (by
      rw [reassoc_of% Subcomplex.lift_ι _ hmem]
      exact transformationArrow_forgetMarked_comp)
  have hf : f ≫ selfModule.arrow (proj G) = transformationArrow forgetMarked :=
    (pullback.lift_fst_assoc _ _ _ _).trans (Subcomplex.lift_ι _ hmem)
  have h₀ : f ≫ selfModule.arrow (proj G) ≫ arrowEnd _ 0 = nerveMap withMarked := by
    rw [reassoc_of% hf, transformationArrow_arrowEnd_zero]
  refine ⟨f, pullback.lift_snd _ _ _, ?_, fun e he => ?_, h₀⟩
  · rw [selfModule.toAlgebra, reassoc_of% hf, transformationArrow_arrowEnd_one]
  · rw [selfModule.isCoCartesianEdge_toBase_iff
      (isCommutativeModule G).isSymmetricMonoidal.1]
    obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine (congrArg (IsCoCartesianEdge (proj G)) ?_).mpr ((OrderedElements.isCoCartesianEdge_iff _
      (withMarked.map φ)).2 ((OrderedElements.isCoCartesianEdge_iff _ φ).1 he))
    exact (congrArg (fun g : nerve _ ⟶ nerve _ => g.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) h₀).trans
      (nerveMap_app_mk₁ withMarked φ)

end OrderedMonoidModule

end InfinityCat
