/-
Families of bundles on formal neighbourhoods that come from the curve.
-/
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.CurveTwist

/-!
# Families of bundles on formal neighbourhoods that come from the curve

A family of bundles with connection on a curve restricts to the formal neighbourhoods of tuples of
points of the curve over the same algebras.  Equivalent families have equivalent restrictions, and
the twist of a restriction by a local system is the restriction of the twist.

## Main definitions

* `LanglandsStatement.neighbourhoodFamily f`: the restriction of a family.

## Main results

* `LanglandsStatement.neighbourhoodFamily_representationTwist`
* `LanglandsStatement.areNaturallyEquivalentOver_neighbourhoodFamily`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat LanglandsTheory SSet

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W V : Prestack k}
  {T : Over (animatedAlgebras k)}

/-- A family of local systems, restricted to the formal neighbourhoods of tuples of points over the
same algebras. -/
def neighbourhoodFamily (f : T ⟶ (localSystems X W).obj) :
    (Over.pullback (operationTuples.toAlgebras X)).obj T ⟶ representationPoints X W :=
  (Over.pullback (operationTuples.toAlgebras X)).map f ≫ curveRestriction X W

/-- The twist of a restricted family is the restriction of the twisted family. -/
theorem neighbourhoodFamily_representationTwist
    (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V)
    (f : T ⟶ (localSystems X W).obj) :
    neighbourhoodFamily f ≫ representationTwist X m τ =
      neighbourhoodFamily (f ≫ (curveTwist X m τ).hom) := by
  rw [neighbourhoodFamily, Category.assoc, curveRestriction_representationTwist,
    ← Functor.map_comp_assoc]
  rfl

/-- Equivalent families have equivalent restrictions. -/
theorem areNaturallyEquivalentOver_neighbourhoodFamily {f f' : T ⟶ (localSystems X W).obj}
    (h : AreNaturallyEquivalentOver (localSystems X W).proj f.left f'.left) :
    AreNaturallyEquivalentOver (representationPoints X W).hom (neighbourhoodFamily f).left
      (neighbourhoodFamily f').left := by
  have := animatedAlgebras.quasicategory k
  have := InfinityCat.quasicategory_tensorObj (nerve FactorisationOperation.{u + 1})
    (animatedAlgebras k)
  have := SSet.leftFibrations.innerFibration
    (LanglandsSpectral.isDiscreteLeftFibration_operationTuples (X := X)).leftFibrations
  have : Quasicategory (operationTuples X).left :=
    quasicategory_of_innerFibration (operationTuples X).hom
  have hW : leftFibrations (representationPoints X W).hom :=
    mappingFibration.leftFibrations_hom (MorphismProperty.pullback_snd
      (P := leftHornInclusions.{u + 1}.rlp) W.obj.hom (operationTuples.toAlgebras X) W.property)
  have := hW.innerFibration
  have hs : leftFibrations (localSystems X W).proj := (localSystems X W).property
  let p := Over.pullback (operationTuples.toAlgebras X)
  have e (g : T ⟶ (localSystems X W).obj) : (p.map g).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ g.left := pullback.lift_fst _ _ _
  refine CatTransfer.areNaturallyEquivalentOver_comp_right (curveRestriction X W).left
    (Over.w (curveRestriction X W)) (areNaturallyEquivalentOver_of_isPullback
      (IsPullback.of_hasPullback (localSystems X W).proj (operationTuples.toAlgebras X))
      (leftFibrations.isCoCartesianFibration hs) ((Over.w (p.map f)).trans (Over.w (p.map f')).symm) ?_)
  refine (congrArg₂ (AreNaturallyEquivalentOver (localSystems X W).proj) (e f) (e f')).mpr ?_
  exact CatTransfer.areNaturallyEquivalentOver_comp_left _ h

end LanglandsStatement

end
