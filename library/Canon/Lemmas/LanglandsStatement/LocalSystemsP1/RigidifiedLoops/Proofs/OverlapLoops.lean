import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LoopsSpec
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.Proofs.Connected
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ConstantFamilies
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Proofs.PointValuesInjective
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Proofs.UnitLoops
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Transfer

/-!
# Loops of rigidified families on a chart

Let `U` be a separated scheme of finite type with a coordinate that has a chart sheet, such as a
chart of the line or an affine curve with an étale coordinate, and `n ≥ 2`.  The families on `U`
rigidified at a rational point have connected loops at the rigidified constant family over
`T ⊕ N[n]`, as soon as the functions with equal images in the first order thickening, or of
derivative zero, are the constants.

## Main results

* `LanglandsStatement.subsingleton_π₀_loops_rigidified_of_isChartSheet`
* `LanglandsStatement.subsingleton_π₀_loops_rigidified_pointSection`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.LeftLocalization
open InfinityCat.mappingFibration
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open SSet (leftFibrations pullbackFibreMap)
open LanglandsStatement.FormalLine (SheetsOf sheetsIncl thickPoint IsChartSheet)

noncomputable section

namespace LanglandsStatement

open ProjectiveLine (pointsFunctorOf)

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {Z : Prestack k}
  {U : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType U.hom] [IsSeparated U.hom]
  {E : ObjectProperty (LinePoint k)} {z : LinePoint k}
  {c : ∀ R : CommAlgCat.{u} k, (pointsFunctorOf k U).obj R → R}

/-- **Connected loops of rigidified families over `T ⊕ N[n]`** on a scheme with a coordinate that
has a chart sheet, as an affine curve with an étale coordinate. -/
theorem subsingleton_π₀_loops_rigidified_of_isChartSheet
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {hmap : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (q : (pointsFunctorOf k U).obj A),
      c B ((pointsFunctorOf k U).map f q) = f.hom (c A q)}
    {t : SheetsOf (coordinateSheets hmap)} (ht : IsChartSheet t finitePoints_thickening_mem)
    (hconst : ∀ q : t ⟶ thickPoint finitePoints_thickening_mem t 2,
      ((sheetsIncl _).map q).toAlgHom (coord k ((sheetsIncl _).obj t).alg) =
          coord k (((sheetsIncl _).obj t).thickening 2).alg →
        ∀ a, ((sheetsIncl _).map q).toAlgHom a =
            (((sheetsIncl _).obj t).toThickening 2).toAlgHom a →
          a ∈ Set.range (algebraMap k ((sheetsIncl _).obj t).alg))
    (η : classifyingPoints k H ⟶ Z.obj)
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η))
        (InfinityCat.arrowTarget Z.obj.left) ≫ InfinityCat.arrowSource Z.obj.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k)))))
    (τ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom))
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U)
    (T N : Type u) [CommRing T] [Algebra k T] [AddCommGroup N] [Module k N] [Module T N]
    [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (SSet.π₀ (HigherCat.hoPullback
      (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
        (resolvedPoint (squareZeroShift k T N (n : ℕ))))
      (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
        (resolvedPoint (squareZeroShift k T N (n : ℕ)))))) := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have : SSet.Quasicategory Z.obj.left := SSet.quasicategory_of_innerFibration Z.obj.hom
  have hk := isStronglyInitial_ofAlgebraFunctor_ground k
  have hTl : leftFibrations (Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom)).hom :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ (leftFibrations_sliceEnd _) Z.property
  let π : Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj :=
    Over.homMk (sliceEnd (torsorVertex H η)) rfl
  obtain ⟨u, hu⟩ := exists_map_spec_loops_torsorVertex η Z.property hk τ hloop
  have hj : (2 : ℤ) ≤ (n : ℤ) := by omega
  let cM := constantsSection (schemeDeRham U).obj (reflLoopsSection (τ ≫ π))
  have hcM : cM ≫ postcomp _ u = constantsSection _ (reflLoopsSection (τ ≫ π) ≫ u) :=
    (constantsSection_comp _ u).symm
  have hT₀ := (HigherCat.isWeakEquivalence_of_rlp_monomorphisms
    (MorphismProperty.pullback_snd (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (sliceEnd (torsorVertex H η) ≫ Z.obj.hom)
      (SSet.const (X := Δ[0]) (resolvedPoint (squareZeroShift k T N (n : ℤ))))
      (rlp_slice_torsorVertex H η Z.property hk))).comp
    HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero
  have : Subsingleton (SSet.π₀ (pullback
      (mapOver.precomp SSet.ι₁ (ι₁_modelsCylinder (squareZeroShiftFst k T N (n : ℤ)))
        (mappingFibration (schemeDeRham U).obj
          (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj).hom)
      (SSet.const (X := Δ[0]) (sectionCylinderPoint (cM ≫ postcomp _ u)
        (SSet.const (X := Δ[0]) (resolvedPoint (CommDGAlgCat.ofAlgebra k T))))))) := by
    rw [hcM]
    exact subsingleton_π₀_fibre_constants_of_isChartSheet hT hmap ht _ T N hj
  refine subsingleton_π₀_loops_rigidified_of_fibrewise Z.property hTl (Prestack.Spec _).2 π τ
    (pointSection p) cM u hu ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr hT₀)
    (ι₀_modelsCylinder (squareZeroShiftFst k T N (n : ℤ)))
    (ι₁_modelsCylinder (squareZeroShiftFst k T N (n : ℤ)))
    (subsingleton_π₀_loops_spec_section hT _ T N hj) ?_
  rw [hcM]
  exact π₀_mk_eq_constants_of_evalSection ht hconst hT p H T _

/-- **Connected loops of rigidified families on a chart over `T ⊕ N[n]`**, with an injective
coordinate. -/
theorem subsingleton_π₀_loops_rigidified_pointSection
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hc : IsReducedCoordinate E (pointsFunctorOf k U) c) (hz : LinePoint.IsChartPoint E z)
    (hker : ∀ D : Derivation k z.alg z.alg, D z.pt = 1 → ∀ a, D a = 0 →
      a ∈ Set.range (algebraMap k z.alg))
    (η : classifyingPoints k H ⟶ Z.obj)
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η))
        (InfinityCat.arrowTarget Z.obj.left) ≫ InfinityCat.arrowSource Z.obj.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k)))))
    (τ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom))
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U)
    (T N : Type u) [CommRing T] [Algebra k T] [AddCommGroup N] [Module k N] [Module T N]
    [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (SSet.π₀ (HigherCat.hoPullback
      (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
        (resolvedPoint (squareZeroShift k T N (n : ℕ))))
      (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
        (resolvedPoint (squareZeroShift k T N (n : ℕ)))))) := by
  obtain ⟨_, ht⟩ := exists_isChartSheet hc hz
  exact subsingleton_π₀_loops_rigidified_of_isChartSheet hT ht
    (fun q hq a ha => FormalLine.mem_range_of_thickening_eq hz hker _
      ((congrArg _ (coord_alg z).symm).trans (hq.trans (coord_alg _))) ha)
    η hloop τ p T N hn

end LanglandsStatement

end
