import Canon.Lemmas.DerivedGeometry.AffineStack.Products
import Canon.Lemmas.DerivedGeometry.AffineStack.Proofs.PointSelfIntersection
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.Postnikov.ClassicalContractible
import Canon.Lemmas.DerivedGeometry.Sieves.RelativeStacks
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LoopsAdjointQuotient
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.OriginFibreLocal
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedComparison

/-!
# The rigidified map out of the fibre of the origin

When the loops at the trivial torsor are `G`, the rigidified self-intersection of the origin is
that of the origin of affine space: Postnikov local, contractible over discrete algebras and
connected over `T ⊕ N[m]` for `m ≥ 2`.  So the rigidified map out of it is an equivalence once its
target satisfies the same and it is bijective on components over `T ⊕ N[1]`.

## Main result

* `LanglandsStatement.ProjectiveLine.isEquivalenceOver_rigidified_origin`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open DerivedGeometry InfinityCat InfinityCat.LeftLocalization Opposite
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [CommRing k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **The rigidified map out of the fibre of the origin is an equivalence**, given the
conditions on its target and on components over `T ⊕ N[1]`. -/
theorem isEquivalenceOver_rigidified_origin (hT : InfinityCat.IsEquivalence (toAnimated k))
    {BG : Prestack k} {Q : Over (animatedAlgebras k : SSet.{u + 1})}
    {η : classifyingPoints k H ⟶ BG.obj} {η' : (adjointQuotient k H).animatedPoints ⟶ Q}
    {z : BG.obj ⟶ Q}
    (hη : SSet.IsUniversalMapTo IsDerivedStack η) (hη' : SSet.IsUniversalMapTo IsDerivedStack η')
    (hz : AreNaturallyEquivalentOver Q.hom (η ≫ z).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η').left)
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.obj.left) ≫
        arrowSource BG.obj.left)
      ((torsorArrows η).app _ (universalPair R)))
    {d : ℕ} (β : Module.Basis (Fin d) k (counitKernel k H).Cotangent)
    (hlZ : IsPostnikovLocal BG.obj)
    (hlU : IsPostnikovLocal (mappingFibration (schemeDeRham (chartLine k)).obj BG.obj))
    (hl₀₁ : IsPostnikovLocal (mappingFibration
      (schemeDeRham (pullback (chartIncl k 0) (chartIncl k 1))).obj BG.obj))
    (m : pathFibreProduct (pathFibreProduct.fst z z)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) ⟶ BG.obj) ⟶
        pathFibreProduct
          (pathFibreProduct.fst
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) BG.obj)
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) BG.obj) ≫
            mappingFibration.evalSection (pointSection (chartLineOne k)) BG.obj)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) ⟶ BG.obj))
    (hdY : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre (pathFibreProduct
          (pathFibreProduct.fst
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) BG.obj)
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) BG.obj) ≫
            mappingFibration.evalSection (pointSection (chartLineOne k)) BG.obj)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) ⟶ BG.obj)) B)))
    (hcY : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ), 2 ≤ n →
      Subsingleton (SSet.π₀ (algebraFibre (pathFibreProduct
          (pathFibreProduct.fst
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) BG.obj)
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) BG.obj) ≫
            mappingFibration.evalSection (pointSection (chartLineOne k)) BG.obj)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) ⟶ BG.obj))
        (squareZeroShift k T N n))))
    (hone : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N],
      Function.Bijective
        (SSet.mapπ₀ (overFibreMap m (resolvedPoint (squareZeroShift k T N (1 : ℕ)))))) :
    IsEquivalenceOver (pathFibreProduct (pathFibreProduct.fst z z) _).hom
      (pathFibreProduct _ _).hom m.left := by
  have hk := isStronglyInitial_ofAlgebraFunctor_ground k
  have hBG : leftFibrations BG.obj.hom := BG.property
  have hQ : leftFibrations Q.hom := hη'.1
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory BG.obj.left := by
    have := hBG.innerFibration
    exact SSet.quasicategory_of_innerFibration BG.obj.hom
  obtain ⟨W, φ, e, η'', -, z₁, hz₁, ηc, u, hφ, he, hη'', hze, -, -, hu, -, horigin⟩ :=
    exists_adjointQuotient_originFibre η η' z hη hη' hz hk
      (fun V hV => isDerivedStack_relativeMaps_of_isEquivalence hT hη.2.1 hV
        (leftFibrations_sliceEnd _)) hloop (Prestack.isDerivedStack_spec hT _)
  obtain ⟨o, -, ⟨P, p, q, hp, hq⟩, hclassical⟩ :=
    exists_originFibre η z φ e z₁ hz₁ ηc u hBG hQ hη''.1 hφ he hze hu horigin hk
  have hS : leftFibrations (Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom)).hom :=
    (isDerivedStack_slice_torsorVertex H η hBG hk).1
  exact isEquivalenceOver_rigidified hT hQ z η hlZ
    (isPostnikovLocal_originFibre hT η z φ e z₁ hz₁ ηc u hBG hQ hη''.1 hφ he hze hu horigin hk)
    (isPostnikovLocal_slice_torsorVertex hBG hk) hlU hl₀₁ m
    (fun B hB => isWeakEquivalence_toUnit_algebraFibre_of_discrete
      (pathFibreProduct.leftFibrations_hom _ _
        (pathFibreProduct.leftFibrations_hom _ _ hBG hBG hQ) hS hBG) hclassical hB)
    hdY
    (fun T _ _ N _ _ _ _ _ _ n hn => subsingleton_π₀_squareZeroShift_of_trivialSpan hT
      (SymmetricAlgebra.equivMvPolynomial β) (rlp_monomorphisms_torsorSlice η hBG hk) o p q hp hq
      T N (by exact_mod_cast hn))
    hcY hone

end LanglandsStatement.ProjectiveLine
