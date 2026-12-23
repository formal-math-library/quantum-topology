import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.Proofs.Kernel
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.Charts
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.DeRhamFinitePoints

/-!
# Families on a chart over a shifted extension with constant end

Let `U` be separated of finite type over a field of characteristic zero with a coordinate that
has a chart sheet, as an étale one on an affine curve does, and `H` a smooth algebra.  Families on
the de Rham prestack of `U` valued in the affine prestack of `H` over the path `C ⊕ N[j] → C`,
`j` at least two, that end at the constant family of a section, form a connected space.

## Main results

* `DerivedGeometry.ι₀_modelsCylinder`, `DerivedGeometry.ι₁_modelsCylinder`: the ends of the path.
* `LanglandsStatement.subsingleton_π₀_fibre_constants_of_isChartSheet`
* `LanglandsStatement.subsingleton_π₀_fibre_constants_of_smooth`: for an injective coordinate.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.mappingFibration
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k} (p : A ⟶ B)

/-- The path of models of a map starts at the resolution of its source. -/
theorem ι₀_modelsCylinder :
    SSet.ι₀ ≫ modelsCylinder p = SSet.const (X := Δ[0]) (resolvedPoint A) :=
  (SSet.const_comp (X := (Δ[0] : SSet.{u + 1})) (SSet.stdSimplex.obj₀Equiv.symm 0)
    (levelsEdge ≫ modelsPoints (resolvedModels (arrowModel p)) (isSemifree_resolvedModels _))).trans
    (congrArg SSet.const (congrArg (fun x => (toAnimated k).app _
      ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _ x)) (ComposableArrows.ext₀ rfl)))

/-- The path of models of a map ends at the resolution of its target. -/
theorem ι₁_modelsCylinder :
    SSet.ι₁ ≫ modelsCylinder p = SSet.const (X := Δ[0]) (resolvedPoint B) :=
  (SSet.const_comp (X := (Δ[0] : SSet.{u + 1})) (SSet.stdSimplex.obj₀Equiv.symm 1)
    (levelsEdge ≫ modelsPoints (resolvedModels (arrowModel p)) (isSemifree_resolvedModels _))).trans
    (congrArg SSet.const (congrArg (fun x => (toAnimated k).app _
      ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _ x)) (ComposableArrows.ext₀ rfl)))

end DerivedGeometry

namespace LanglandsStatement

open ProjectiveLine (pointsFunctorOf)

variable {k : Type u} [Field k] [CharZero k]
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  {U : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType U.hom] [IsSeparated U.hom]
  {E : ObjectProperty (LinePoint k)} {τ : LinePoint k}
  {c : ∀ R : CommAlgCat.{u} k, (pointsFunctorOf k U).obj R → R}
  (hc : IsReducedCoordinate E (pointsFunctorOf k U) c) (hτ : LinePoint.IsChartPoint E τ)
  {H : Type u} [CommRing H] [Algebra k H] [Algebra.Smooth k H]

include hT in
/-- **Families over a shifted extension that end at a constant one form a connected space.** -/
theorem subsingleton_π₀_fibre_constants_of_isChartSheet
    (hmap : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : (pointsFunctorOf k U).obj R),
      c S ((pointsFunctorOf k U).map f p) = f.hom (c R p))
    {τ' : FormalLine.SheetsOf (coordinateSheets hmap)}
    (hτ' : FormalLine.IsChartSheet τ' finitePoints_thickening_mem)
    (σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj)
    (C N : Type u) [CommRing C] [Algebra k C] [AddCommGroup N] [Module k N] [Module C N]
    [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N] {j : ℤ} (hj : 2 ≤ j) :
    Subsingleton (SSet.π₀ (Limits.pullback
      (mapOver.precomp SSet.ι₁ (ι₁_modelsCylinder (squareZeroShiftFst k C N j))
        (mappingFibration (schemeDeRham U).obj
          (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj).hom)
      (SSet.const (X := Δ[0]) (sectionCylinderPoint (constantsSection (schemeDeRham U).obj σ)
        (SSet.const (X := Δ[0]) (resolvedPoint (CommDGAlgCat.ofAlgebra k C))))))) := by
  let R := resolvedAlgebra (CommDGAlgCat.ofAlgebra k H)
  let p := squareZeroShiftFst k C N j
  let W := (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj
  have key : ∀ (t : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)
      (h : SSet.ι₁ ≫ modelsCylinder p = t),
      Subsingleton (SSet.π₀ (Limits.pullback
        (mapOver.precomp SSet.ι₁ h (mappingFibration (schemeDeRham U).obj W).hom)
        (SSet.const (X := Δ[0])
          (sectionCylinderPoint (constantsSection (schemeDeRham U).obj σ) t)))) := by
    rintro t rfl
    exact Prestack.subsingleton_π₀_fibre_constants_of_cylinderMaps p hmap R hT σ
      (fun V hV => isLocalAlong_dgPoints_schemeDeRham U hV)
      (isWeakEquivalence_toCylinderMaps hmap p R (squareZeroShift_connective k C N (by omega))
        fun i hi => (Submodule.eq_bot_iff _).2 fun _ hx =>
          CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi.ne hx)
      (fun v => subsingleton_π₀_fibre_cylinderMaps_of_smooth hmap C N hj hτ' v)
  exact key _ _

include hT hc hτ in
/-- **Families over a shifted extension that end at a constant one form a connected space**, on a
chart with an injective coordinate. -/
theorem subsingleton_π₀_fibre_constants_of_smooth
    (σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj)
    (C N : Type u) [CommRing C] [Algebra k C] [AddCommGroup N] [Module k N] [Module C N]
    [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N] {j : ℤ} (hj : 2 ≤ j) :
    Subsingleton (SSet.π₀ (Limits.pullback
      (mapOver.precomp SSet.ι₁ (ι₁_modelsCylinder (squareZeroShiftFst k C N j))
        (mappingFibration (schemeDeRham U).obj
          (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj).hom)
      (SSet.const (X := Δ[0]) (sectionCylinderPoint (constantsSection (schemeDeRham U).obj σ)
        (SSet.const (X := Δ[0]) (resolvedPoint (CommDGAlgCat.ofAlgebra k C))))))) := by
  obtain ⟨_, hτ'⟩ := exists_isChartSheet hc hτ
  exact subsingleton_π₀_fibre_constants_of_isChartSheet hT hc.map hτ' σ C N hj

end LanglandsStatement

end
