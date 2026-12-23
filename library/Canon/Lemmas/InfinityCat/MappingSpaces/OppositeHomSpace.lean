import Canon.AlgebraicTopology.Quasicategory.OpDuality
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# The cylinder of a map into the mapping space of the opposite

Under `Map_C(x, y)ᵒᵖ ≅ Map_{Cᵒᵖ}(y, x)` the cylinder of the opposite of a map is the opposite of
its cylinder, read backwards.

## Main results

* `InfinityCat.homSpaceCylinder_op`: the formula.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open Limits Opposite

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

/-- The comparison of opposites of products is inverse to the one by the identity on simplices. -/
theorem inv_prodComparison_opFunctor (X Y : SSet.{u}) :
    inv (CartesianMonoidalCategory.prodComparison opFunctor X Y) = opTensor X Y :=
  IsIso.inv_eq_of_hom_inv_id (by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    rfl)

/-- The comparison of opposites of path spaces reads a path backwards. -/
theorem uncurry_comp_pathOpIso {Z C : SSet.{u}} (g : Z ⟶ (ihom Δ[1]).obj C) :
    uncurry (opFunctor.map g ≫ (pathOpIso C).hom) =
      (stdSimplexOpIso 1).inv ▷ Z.op ≫ opTensor Δ[1] Z ≫ opFunctor.map (uncurry g) := by
  have e : Δ[1].op ◁ opFunctor.map g ≫ inv (CartesianMonoidalCategory.prodComparison opFunctor Δ[1] ((ihom Δ[1]).obj C)) =
      inv (CartesianMonoidalCategory.prodComparison opFunctor Δ[1] Z) ≫ opFunctor.map (Δ[1] ◁ g) := by
    rw [inv_prodComparison_opFunctor, inv_prodComparison_opFunctor]
    rfl
  simp only [pathOpIso, Iso.trans_hom, asIso_hom, Iso.app_hom, preIsoOfIso, Iso.symm_hom]
  rw [← Category.assoc, uncurry_natural_left, uncurry_pre]
  erw [whisker_exchange_assoc]
  rw [MonoidalCategory.whiskerLeft_comp_assoc, expComparison_ev, reassoc_of% e,
    inv_prodComparison_opFunctor, uncurry_eq, Functor.map_comp]

/-- The map `Map_C(x, y)ᵒᵖ ⟶ Map_{Cᵒᵖ}(y, x)` on paths. -/
theorem homSpaceOpIso_hom_paths (C : SSet.{u}) (x y : C _⦋0⦌) :
    (homSpaceOpIso C x y).hom ≫ homSpacePaths C.op (opObjEquiv.symm y) (opObjEquiv.symm x) =
      opFunctor.map (homSpacePaths C x y) ≫ (pathOpIso C).hom := by
  have := SSet.isIso_tensorSelfOpSwap C
  unfold homSpaceOpIso
  simp only [homSpacePaths]
  erw [Iso.trans_hom, asIso_hom, Category.assoc, pullback.lift_fst, ← Category.assoc,
    PreservesPullback.iso_hom_fst]
  rfl

/-- The cylinder of the opposite of a map into `Map_C(x, y)`, in `Map_{Cᵒᵖ}(y, x)`, is the
opposite of its cylinder. -/
theorem homSpaceCylinder_op {Z C : SSet.{u}} {x y : C _⦋0⦌} (k : Z ⟶ homSpace C x y) :
    (β_ Z.op Δ[1]).hom ≫ homSpaceCylinder (opFunctor.map k ≫ (homSpaceOpIso C x y).hom) =
      opCylinder Z ≫ opFunctor.map ((β_ Z Δ[1]).hom ≫ homSpaceCylinder k) := by
  unfold homSpaceCylinder
  rw [Category.assoc, homSpaceOpIso_hom_paths, ← Category.assoc, ← Functor.map_comp,
    uncurry_comp_pathOpIso]
  generalize uncurry (k ≫ homSpacePaths C x y) = h
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  exact congrArg (fun t ↦ opObjEquiv.symm (h.app _ ((t, opObjEquiv p.1) : (Δ[1] ⊗ Z).obj _)))
    (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ rfl))))

end InfinityCat
