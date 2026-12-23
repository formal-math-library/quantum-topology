import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.UniversalHom
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.CoherentMapsOut
import Canon.Lemmas.InfinityCat.KanNerveConstColimit

/-!
# The maps out of an object are corepresented by it

For a simplicial category with Kan mapping objects the identity of an object is a universal arrow
from the point to the nerve of the maps out of it.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1.

## Main results

* `CoherentNerve.exists_isUniversalArrow_mapsOutFunctor`
-/

universe v

open CategoryTheory Simplicial Opposite SimplicialCategory SSet InfinityCat

noncomputable section

namespace CoherentNerve

variable {C : Type (v + 1)} [Category.{v} C] [SimplicialCategory C]
  [∀ X Y : C, KanComplex (sHom X Y)]

/-- The identity of an object is a universal morphism from the point to the maps out of it. -/
theorem isUniversalHom_mapsOutPoint (V : C)
    {Z : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y}
    [∀ c, Unique (Z.obj.obj c)] : IsUniversalHom (mapsOutFunctor V) (mapsOutPoint V Z) :=
  fun S d => by
  refine ⟨fun f g h => ?_, fun w => ?_⟩
  · exact (pointValue_mapsOutPoint V f).symm.trans
      ((congrArg SSet.pointValue h).trans (pointValue_mapsOutPoint V g))
  · let x : (sHom V S).obj d := SSet.pointValue (Z := Z.obj) (X := sHom V S) w
    refine ⟨x, Eq.trans (SSet.pointSimplex_pointValue (Z := Z.obj) _).symm
      (Eq.trans (congrArg SSet.pointSimplex ?_) (SSet.pointSimplex_pointValue _))⟩
    exact pointValue_mapsOutPoint V x

/-- The identity of an object is a universal element of the maps out of it. -/
theorem exists_isUniversalArrow_mapsOutFunctor (V : C) :
    ∃ η : SSet.Edge kanComplexNerve.point.{v}
        ((mapOfEnriched (mapsOutFunctor V)).app (op ⦋0⦌) (vertexOf V)),
      IsUniversalArrow (mapOfEnriched (mapsOutFunctor V)) η := by
  have := KanNerveConstColimit.kanComplex_sHom.{v}
  let P : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y :=
    kanComplexNerve.point.{v}.obj ⟨⟨0⟩⟩
  have hP : ∀ c, Unique (P.obj.obj c) := fun _ => SSet.stdSimplex.objEquiv.unique
  have hv : ∀ {D : Type (v + 1)} [Category.{v} D] [SimplicialCategory D] (X : D),
      objVertex X = vertexOf X := fun X => eq_vertexOf_obj (objVertex X)
  rw [eq_vertexOf_obj kanComplexNerve.point.{v}]
  exact ⟨SSet.Edge.mk (nerveEdge (mapsOutPoint V P)).edge
    ((nerveEdge _).src_eq.trans (hv P)) ((nerveEdge _).tgt_eq.trans ((hv _).trans
      (eq_vertexOf_obj ((mapOfEnriched (mapsOutFunctor V)).app _ (vertexOf V))).symm)),
    (isUniversalHom_mapsOutPoint V).isUniversalArrow _ rfl⟩

end CoherentNerve
