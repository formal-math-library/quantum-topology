/-
Twists of bundles on a curve and on formal neighbourhoods of its points.
-/
import Canon.Lemmas.LanglandsTheory.Tori.TwistEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.TwistNatural

/-!
# Twists of bundles on the curve

The centre `Z` of a group `G` twists `G`-bundles with connection on a curve by `Z`-torsors with
connection.  A bundle on the curve restricts to the formal neighbourhoods of tuples of its points,
and there the twist of the restriction is the restriction of the twist.

## Main definitions

* `LanglandsStatement.curveTwist X m τ`: the twist of bundles on the curve.
* `LanglandsStatement.curveRestriction X W`: restriction to the formal neighbourhoods.

## Main results

* `LanglandsStatement.curveRestriction_representationTwist`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat LanglandsTheory

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W V : Prestack k}
  (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V)

/-- The twist of local systems on `X` with values in `W` by a local system `τ`, for an action `m`
of `V` on `W`. -/
def curveTwist : localSystems X W ⟶ localSystems X W :=
  ObjectProperty.homMk (mappingFibration.postcompAt (Over.homMk (actAt m τ) (actAt_proj m τ)))

/-- The map of the incidences to the de Rham prestack of `X`, over the map of the tuples to their
algebras. -/
abbrev incidenceToCurve : (Over.map (operationTuples.toAlgebras X)).obj (operationIncidence X) ⟶
    (schemeDeRham X).obj :=
  Over.homMk (operationIncidencePoint X) (operationIncidencePoint_proj X)

variable (W) in
/-- Restriction of local systems on `X` to the formal neighbourhoods of tuples. -/
def curveRestriction : (Over.pullback (operationTuples.toAlgebras X)).obj (localSystems X W).obj ⟶
    representationPoints X W :=
  mappingFibration.comap _ (incidenceToCurve X) W.obj

/-- Restriction to formal neighbourhoods commutes with the twists. -/
theorem curveRestriction_representationTwist :
    curveRestriction X W ≫ representationTwist X m τ =
      (Over.pullback (operationTuples.toAlgebras X)).map (curveTwist X m τ).hom ≫
        curveRestriction X W := by
  refine Eq.trans ?_ (postcompAt_comap (incidenceToCurve X)
    (Over.homMk (actAt m τ) (actAt_proj m τ))).symm
  refine congrArg (curveRestriction X W ≫ mappingFibration.postcompAt ·)
    (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · exact (twistAt_left m τ).trans (pullback.lift_fst _ _ _).symm
  · exact (Over.w _).trans (Over.w _).symm

end LanglandsStatement

end
