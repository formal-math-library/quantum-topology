import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.PrestackProduct
import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationAdjunct

/-!
# The point of a local system

A map `X_dR ⟶ Z` is a local system, so it gives a point of the prestack of local systems; the
universal local system restricted to that point is the map.

## Main definitions and results

* `LanglandsStatement.pointOfSystem f`: the point of a map `f : X_dR ⟶ Z`.
* `LanglandsStatement.lift_pointOfSystem_eval`: its restriction of the universal local system.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry InfinityCat
open SSet.ArrowRetraction

namespace LanglandsStatement

/-- Evaluation at a point of the map of triples that takes the end and maps it along `f`. -/
theorem evalSimplex_ofAdjunct_end {S : SSet.{u}} {N W T : Over S} (f : N ⟶ W)
    {n : SimplexCategoryᵒᵖ} (t : T.left.obj n) (z : SSet.stdSimplex.obj n.unop ⟶ N.left)
    (hz : z ≫ N.hom = MappingSimplex.base ((mappingFibration.ofAdjunct
      (Over.homMk (U := (arrowsOut N).obj T) (V := N) (pullback.snd _ _) rfl ≫ f)).left.app n t)) :
    mappingFibration.evalSimplex ((mappingFibration.ofAdjunct
      (Over.homMk (U := (arrowsOut N).obj T) (V := N) (pullback.snd _ _) rfl ≫ f)).left.app n t)
        z hz = SSet.yonedaEquiv (z ≫ f.left) := by
  refine congrArg SSet.yonedaEquiv ?_
  rw [mappingFibration.ofAdjunct_map_left]
  change _ ≫ _ ≫ arrowTriplesMap _ _ N.hom ≫ tripleEnd T.hom N.hom ≫ f.left = _
  refine (congrArg (fun e => _ ≫ _ ≫ e) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ f.left) (triplesLift_end _ _ _ _ _ _ _)))).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ f.left) (pullback.lift_snd _ _ _)))).trans ?_
  exact pullback.lift_snd_assoc _ _ _ _

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}

/-- The point of the prestack of local systems given by a map `X_dR ⟶ Z`. -/
def pointOfSystem (f : schemeDeRham X ⟶ Z) : Prestack.point k ⟶ localSystems X Z :=
  ObjectProperty.homMk (mappingFibration.ofAdjunct
    (Over.homMk (U := (arrowsOut (schemeDeRham X).obj).obj (Prestack.point k).obj)
      (V := (schemeDeRham X).obj) (pullback.snd _ _) rfl ≫ f.hom))

/-- The universal local system restricted to the point of a map is the map. -/
theorem lift_pointOfSystem_eval (f : schemeDeRham X ⟶ Z) :
    Prestack.prod.lift (Prestack.toPoint (schemeDeRham X) ≫ pointOfSystem f)
        (𝟙 (schemeDeRham X)) ≫
      (ObjectProperty.homMk (universalLocalSystem X Z) :
        Prestack.prod (localSystems X Z) (schemeDeRham X) ⟶ Z) = f := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun p => ?_)))
  let h := Prestack.toPoint (schemeDeRham X) ≫ pointOfSystem f
  let q := (Prestack.Hom.points (Prestack.prod.lift h (𝟙 (schemeDeRham X)))).app n p
  have hl : mappingFibration.pairLeft q =
      (Prestack.Hom.points (pointOfSystem f)).app n ((schemeDeRham X).proj.app n p) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst (Prestack.Hom.points h)
      (Prestack.Hom.points (𝟙 (schemeDeRham X)))
      ((Prestack.Hom.points_proj _).trans (Prestack.Hom.points_proj _).symm)) n) p
  have hr : mappingFibration.pairRight q = SSet.yonedaEquiv.symm p :=
    congrArg SSet.yonedaEquiv.symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd (Prestack.Hom.points h)
        (Prestack.Hom.points (𝟙 (schemeDeRham X)))
        ((Prestack.Hom.points_proj _).trans (Prestack.Hom.points_proj _).symm)) n) p)
  refine (mappingFibration.evalSimplex_congr hl hr
    (h := mappingFibration.pairRight_hom q)
    (h' := ((congrArg (· ≫ _) hr).symm.trans (mappingFibration.pairRight_hom q)).trans
      (congrArg MappingSimplex.base hl))).trans ?_
  refine (evalSimplex_ofAdjunct_end (T := (Prestack.point k).obj) f.hom
    ((schemeDeRham X).proj.app n p) _ _).trans ?_
  exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ p))

end LanglandsStatement

end
