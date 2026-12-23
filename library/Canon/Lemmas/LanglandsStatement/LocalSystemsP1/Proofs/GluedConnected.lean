import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.Postnikov.LocalPathFibreProduct
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.ChartPostnikovLocal
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedChartConnected
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TorsorSliceLocal

/-!
# Rigidified glued families of a Postnikov local classifying stack

For a Postnikov local target the rigidified families on the line are Postnikov local.  So when
the rigidified glued families are contractible over discrete algebras and the loops at the
rigidified constant family on the line are connected over `T ⊕ N[j]` for `j ≥ 2`, the ends of the
rigidified glued families have one component each over `T ⊕ N[n]` for `n ≥ 1`; with connected
loops on the overlap they form connected spaces for `n ≥ 2`.

## Main results

* `LanglandsStatement.ProjectiveLine.isPostnikovLocal_rigidified_chartLine`
* `LanglandsStatement.ProjectiveLine.subsingleton_range_mapπ₀_ends_of_isPostnikovLocal`
* `LanglandsStatement.ProjectiveLine.subsingleton_π₀_glued_of_isPostnikovLocal`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.LeftLocalization
open InfinityCat.mappingFibration (sectionFibrePoint constantsRigidSection)
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} (η : classifyingPoints k H ⟶ Z.obj)

variable (hT : InfinityCat.IsEquivalence (toAnimated k)) (hlZ : IsPostnikovLocal Z.obj)

include hT hlZ in
/-- The families on the line rigidified by the trivial torsor are Postnikov local. -/
theorem isPostnikovLocal_rigidified_chartLine
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ chartLine k) :
    IsPostnikovLocal
      (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj)
        (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) := by
  have := animatedAlgebras.quasicategory k
  have hk := isStronglyInitial_ofAlgebraFunctor_ground k
  exact IsPostnikovLocal.pathFibreProduct (mappingFibration.leftFibrations_hom Z.property)
    (isDerivedStack_slice_torsorVertex H η Z.property hk).1 Z.property
    (isPostnikovLocal_chartSystems hT Z.property hlZ).1
    (isPostnikovLocal_slice_torsorVertex Z.property hk) hlZ _ _

variable (τ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
    Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom))
  (hdY : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
    HigherCat.IsWeakEquivalence (toUnit (algebraFibre (pathFibreProduct
        (pathFibreProduct.fst
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
          mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
        (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) B)))
  (hU : ∀ (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ chartLine k) (T : Type u) [CommRing T]
    [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N]
    [IsCentralScalar T N] [IsScalarTower k T N] (j : ℕ), 2 ≤ j →
      Subsingleton (SSet.π₀ (HigherCat.hoPullback
        (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
          (resolvedPoint (squareZeroShift k T N j)))
        (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
          (resolvedPoint (squareZeroShift k T N j))))))
  (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]

include hT hlZ τ hdY hU in
/-- **The ends of rigidified glued families over `T ⊕ N[n]`, `n ≥ 1`,** have one component
each. -/
theorem subsingleton_range_mapπ₀_ends_of_isPostnikovLocal (n : ℕ) (hn : 1 ≤ n) :
    (Set.range (SSet.mapπ₀ (overFibreMap
        ((pathFibreProduct.fst _ _ : (pathFibreProduct
            (pathFibreProduct.fst
              (mappingFibration.precomp
                (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
              (mappingFibration.precomp
                (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
              mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
            (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
              Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) ⟶ _) ≫
          pathFibreProduct.fst _ _)
        (resolvedPoint (squareZeroShift k T N n))))).Subsingleton ∧
      (Set.range (SSet.mapπ₀ (overFibreMap
        ((pathFibreProduct.fst _ _ : (pathFibreProduct
            (pathFibreProduct.fst
              (mappingFibration.precomp
                (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
              (mappingFibration.precomp
                (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
              mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
            (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
              Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) ⟶ _) ≫
          pathFibreProduct.snd _ _)
        (resolvedPoint (squareZeroShift k T N n))))).Subsingleton :=
  subsingleton_range_mapπ₀_ends η τ T N n (isStronglyInitial_ofAlgebraFunctor_ground k)
    (fun p => (isPostnikovLocal_rigidified_chartLine η hT hlZ p).split T N n) hdY
    fun p => hU p T N (n + 1) (by omega)

include hT hlZ τ hdY hU in
/-- **Connected rigidified glued families over `T ⊕ N[n]`, `n ≥ 2`.** -/
theorem subsingleton_π₀_glued_of_isPostnikovLocal (n : ℕ) (hn : 2 ≤ n)
    (h₀₁ : ∀ q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
        pullback (chartIncl k 0) (chartIncl k 1),
      Subsingleton (SSet.π₀ (HigherCat.hoPullback
        (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection q))
          (resolvedPoint (squareZeroShift k T N n)))
        (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection q))
          (resolvedPoint (squareZeroShift k T N n)))))) :
    Subsingleton (SSet.π₀ (algebraFibre (pathFibreProduct
        (pathFibreProduct.fst
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
          mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
        (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) (squareZeroShift k T N n))) :=
  subsingleton_π₀_glued_squareZeroShift η τ T N n (isStronglyInitial_ofAlgebraFunctor_ground k)
    (fun p => (isPostnikovLocal_rigidified_chartLine η hT hlZ p).split T N n) hdY
    (fun p => hU p T N (n + 1) (by omega)) h₀₁

end LanglandsStatement.ProjectiveLine

end
