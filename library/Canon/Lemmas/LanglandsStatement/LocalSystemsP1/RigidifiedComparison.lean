import Canon.Lemmas.DerivedGeometry.Postnikov.LocalPathFibreProduct
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedEquivalence

/-!
# The rigidified map along Postnikov towers

The rigidified self-intersection of the origin and the rigidified glued families on the projective
line are local along Postnikov towers and squares, the second as a fibre product by paths of
prestacks that are.  A map between them is an equivalence once both have contractible fibres over
discrete algebras and connected ones over `T ⊕ N[m]` for `m ≥ 2`, and it is bijective on
components over `T ⊕ N[1]`.

## Main result

* `LanglandsStatement.ProjectiveLine.isEquivalenceOver_rigidified`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open DerivedGeometry InfinityCat InfinityCat.LeftLocalization Opposite
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [CommRing k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {Q : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **The rigidified map is an equivalence** when its source and target, local along Postnikov
towers and squares, satisfy the conditions of the comparison on split extensions. -/
theorem isEquivalenceOver_rigidified (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hQ : leftFibrations Q.hom) (z : Z.obj ⟶ Q) (η : classifyingPoints k H ⟶ Z.obj)
    (hlZ : IsPostnikovLocal Z.obj)
    (hlX : IsPostnikovLocal (pathFibreProduct (pathFibreProduct.fst z z)
      (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)))
    (hlS : IsPostnikovLocal (Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom)))
    (hlU : IsPostnikovLocal (mappingFibration (schemeDeRham (chartLine k)).obj Z.obj))
    (hl₀₁ : IsPostnikovLocal (mappingFibration
      (schemeDeRham (pullback (chartIncl k 0) (chartIncl k 1))).obj Z.obj))
    (m : pathFibreProduct (pathFibreProduct.fst z z)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) ⟶
        pathFibreProduct
          (pathFibreProduct.fst
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
            mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj))
    (hdX : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre (pathFibreProduct (pathFibreProduct.fst z z)
        (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) B)))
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
    (hcX : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ), 2 ≤ n →
      Subsingleton (SSet.π₀ (algebraFibre (pathFibreProduct (pathFibreProduct.fst z z)
        (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj))
        (squareZeroShift k T N n))))
    (hcY : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ), 2 ≤ n →
      Subsingleton (SSet.π₀ (algebraFibre (pathFibreProduct
          (pathFibreProduct.fst
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
            mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj))
        (squareZeroShift k T N n))))
    (hone : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N],
      Function.Bijective
        (SSet.mapπ₀ (overFibreMap m (resolvedPoint (squareZeroShift k T N (1 : ℕ)))))) :
    IsEquivalenceOver (pathFibreProduct (pathFibreProduct.fst z z) _).hom
      (pathFibreProduct _ _).hom m.left := by
  have := animatedAlgebras.quasicategory k
  have hS : leftFibrations (Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom)).hom := by
    have := Z.property.innerFibration
    have : SSet.Quasicategory Z.obj.left := SSet.quasicategory_of_innerFibration Z.obj.hom
    exact MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ (leftFibrations_sliceEnd _)
      Z.property
  have hM : ∀ N : Over (animatedAlgebras k : SSet.{u + 1}),
      leftFibrations (mappingFibration N Z.obj).hom := fun N =>
    mappingFibration.leftFibrations_hom Z.property
  let a := mappingFibration.precomp
    (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj
  let b := mappingFibration.precomp
    (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj
  have hzz := pathFibreProduct.leftFibrations_hom z z Z.property Z.property hQ
  have hab := pathFibreProduct.leftFibrations_hom a b (hM _) (hM _) (hM _)
  have hlab := IsPostnikovLocal.pathFibreProduct (hM _) (hM _) (hM _) hlU hlU hl₀₁ a b
  have hX := pathFibreProduct.leftFibrations_hom (pathFibreProduct.fst z z)
    (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
      Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) hzz hS Z.property
  have hY := pathFibreProduct.leftFibrations_hom (pathFibreProduct.fst a b ≫
      mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
    (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
      Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) hab hS Z.property
  have hlY := IsPostnikovLocal.pathFibreProduct hab hS Z.property hlab hlS hlZ
    (pathFibreProduct.fst a b ≫
      mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
    (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
      Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)
  exact IsPostnikovLocal.isEquivalenceOver hT hX hY m hlX hlY hdX hdY hcX hcY hone

end LanglandsStatement.ProjectiveLine

end
