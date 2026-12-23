/-
Anomalous theories at surfaces without points.
-/
import Canon.Bordism.Higher.DBrane
import Canon.Lemmas.HigherCat.ClosedCellsHomotopy
import Canon.FurtherNotions.AnomalousTheory

/-!
# Anomalous theories on closed 3-manifolds

A filling of the surface without points is a closed 3-manifold.  On these and on the 4-dimensional
bordisms between them the anomalous theory of a boundary condition for `S`, which consists of its
values at closed 3-morphisms, is the theory `S`.

* `Supplements.nonempty_inclusion_comp_anomalousTheory_iso`: the statement for every target.
* `Supplements.nonempty_inclusion_comp_linearTheory_iso`: the statement for vector spaces.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open Bundle PrTensor FurtherNotions

namespace Supplements

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
  {S : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) B).Obj}

/-- On closed 3-manifolds and the bordisms between them the anomalous theory of a boundary condition
for `S` is `S`. -/
theorem nonempty_inclusion_comp_anomalousTheory_iso
    (R : {R : (symmMonoidalFun (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) B).Obj //
      IsDBrane R S}) :
    Nonempty (hoCat.map (closedCellsMap 3 (n := 1)
        (PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin 4)) E 4 4)) ⋙
          hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) R.1) ≅
      hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) S)) :=
  nonempty_closedCellsMap_comp_closedCellsValue_iso (k := 3)
    (F := PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) R.2.1.2 _ R.2.2

/-- The same for their values in vector spaces. -/
theorem nonempty_inclusion_comp_linearTheory_iso {k : Type} [Field k] {T : SubBrTens k}
    {Q : BrTensPresentation T B} (hQ : Q.IsStrictAtUnit)
    (R : {R : (symmMonoidalFun (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) B).Obj //
      IsDBrane R S}) :
    Nonempty (hoCat.map (closedCellsMap 3 (n := 1)
        (PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin 4)) E 4 4)) ⋙
          BrTensPresentation.valueEndofunctor (isStrictAtUnitTwo_zeroHom hQ) R.1 ⋙
            BrTensPresentation.evalAtField ≅
      BrTensPresentation.valueEndofunctor (isStrictAtUnitTwo_zeroHom hQ) S ⋙
        BrTensPresentation.evalAtField) := by
  obtain ⟨i⟩ := nonempty_inclusion_comp_anomalousTheory_iso R
  have := BrTensPresentation.isEquivalence_unitLoops (isStrictAtUnitTwo_zeroHom hQ)
  let L := (BrTensPresentation.unitLoops (isStrictAtUnitTwo_zeroHom hQ)).inv
  exact ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((Functor.associator _ _ L).symm ≪≫ Functor.isoWhiskerRight i L)
      BrTensPresentation.evalAtField⟩

end Supplements
