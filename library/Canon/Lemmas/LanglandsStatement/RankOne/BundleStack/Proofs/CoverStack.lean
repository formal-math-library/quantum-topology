import Canon.LanglandsStatement.RankOne.Poincare
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.AnyField
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SourceInvariance
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ChartSelfIntersection
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PoleDeformations
import Canon.Lemmas.LanglandsSpectral.LS.CurveGluing
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.CoverGeneration

/-!
# Maps from a curve are maps from the diagram of its charts

The two charts of a smooth projective curve and their overlap generate a prestack with the same
maps to derived stacks as the curve.  So the maps from the curve to a derived stack form a Postnikov
local prestack with connected deformations above degree zero when the stack has connected
deformations.

## Main results

* `LanglandsStatement.exists_coverSupport`
* `LanglandsStatement.isPostnikovLocal_maps_curve`, `injectiveOnShift_maps_curve`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial AlgebraicGeometry
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat LanglandsSpectral
open ClassicalLanglands
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

noncomputable section

namespace LanglandsStatement

section Ground

variable (k : Type u) [Field k]

/-- Algebras of finite type as classical points of the point. -/
def groundPoints :
    RanContractible.Algebras k ⥤ ReductionPoint (𝟙_ (Over (Spec (CommRingCat.of k)))) where
  obj A := Functor.elementsMk _ A (toUnit _)
  map f := CategoryOfElements.homMk _ _ f (toUnit_unique _ _)
  map_id _ := rfl
  map_comp _ _ := rfl

end Ground

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

attribute [local instance] TwoChartCurve.finiteType₀ TwoChartCurve.finiteType₁
  TwoChartCurve.finiteType

/-- The algebras of the charts of a curve and of their overlap. -/
def coverAlgebras : CoverVertex.{u} ⥤ RanContractible.Algebras k :=
  ObjectProperty.lift _ (coverPoints C ⋙ CategoryOfElements.π _) (by
    rintro (_ | _ | _)
    exacts [TwoChartCurve.finiteType₀ _, TwoChartCurve.finiteType₁ _, TwoChartCurve.finiteType _])

/-- The charts of a curve and their overlap as a diagram of classical points. -/
def coverDiagram : CoverVertex.{u} ⥤ ReductionPoint (𝟙_ (Over (Spec (CommRingCat.of k)))) :=
  coverAlgebras C ⋙ groundPoints k

/-- **What the charts generate has the same maps to derived stacks as the curve.** -/
theorem exists_coverSupport :
    ∃ χ : diagramSupport (coverDiagram C) ⟶ (schemePrestack X).toPrestack.obj,
      diagramUnit (coverDiagram C) ≫ χ =
          diagramPointsMap (coverPoints C) ≫ (schemePrestack X).toPrestackUnit ∧
        ∀ V : Over (animatedAlgebras k : SSet.{u + 1}), IsDerivedStack V →
          SSet.IsLocalAlong χ V := by
  let e : Over.mk (nerveMap (coverDiagram C ⋙ ReductionPoint.forget _) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (schemePrestack X).toPrestack.obj :=
    diagramPointsMap (coverPoints C) ≫ (schemePrestack X).toPrestackUnit
  have := leftAnodyne_diagramUnit (coverDiagram C) _ (schemePrestack X).toPrestack.property
  have sq : CommSq e.left (diagramUnit (coverDiagram C)).left (schemePrestack X).toPrestack.obj.hom
      (diagramSupport (coverDiagram C)).hom :=
    ⟨(Over.w e).trans (Over.w (diagramUnit (coverDiagram C))).symm⟩
  let χ : diagramSupport (coverDiagram C) ⟶ (schemePrestack X).toPrestack.obj :=
    Over.homMk sq.lift sq.fac_right
  have hχ : diagramUnit (coverDiagram C) ≫ χ = e := Over.OverMorphism.ext sq.fac_left
  refine ⟨χ, hχ, fun V hV => ?_⟩
  refine (SSet.isLocalAlong_of_leftAnodyne (diagramUnit (coverDiagram C))
    (leftAnodyne_diagramUnit _) hV.1).of_comp_left ?_
  rw [hχ]
  exact (isLocalAlong_coverPoints C hV).comp (isLocalAlong_toPrestackUnit _ hV.1)

attribute [local instance] DivisionRing.toRatAlgebra

variable {Z : Prestack k} (hZ : IsDerivedStack Z.obj)

include hZ

/-- **Maps from a curve to a derived stack are maps from the diagram of its charts.** -/
theorem exists_mapsToCover :
    ∃ φ : (maps (schemePrestack X).toPrestack Z).obj ⟶ (diagramStack (coverDiagram C) Z).obj,
      IsEquivalenceOver (maps (schemePrestack X).toPrestack Z).obj.hom
        (diagramStack (coverDiagram C) Z).obj.hom φ.left := by
  obtain ⟨χ, -, h⟩ := exists_coverSupport C
  exact ⟨mappingFibration.precomp χ Z.obj, DerivedGeometry.isEquivalenceOver_precomp_of_isLocalAlong
    χ (leftFibrations_diagramSupport _) (schemePrestack X).toPrestack.property h hZ⟩

variable (X) in
/-- **Maps from a curve to a Postnikov local derived stack form a Postnikov local prestack.** -/
theorem isPostnikovLocal_maps_curve (hl : IsPostnikovLocal Z.obj) :
    IsPostnikovLocal (maps (schemePrestack X).toPrestack Z).obj := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨φ, hφ⟩ := exists_mapsToCover C hZ
  exact isPostnikovLocal_of_isEquivalenceOver (maps _ Z).property (diagramStack _ Z).property φ hφ
    (isPostnikovLocal_diagramStack _ hl)

variable (X) in
/-- **Maps from a curve have connected deformations above degree zero** if their target has
connected deformations. -/
theorem injectiveOnShift_maps_curve (hl : IsPostnikovLocal Z.obj)
    (hi : ∀ n : ℕ, InjectiveOnShift Z.obj n) (n : ℕ) :
    InjectiveOnShift (maps (schemePrestack X).toPrestack Z).obj ((n : ℤ) + 1) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨φ, hφ⟩ := exists_mapsToCover C hZ
  exact (injectiveOnShift_diagramStack_of_two (coverDiagram C) ⟨CoverVertex.fromFirst⟩
    ⟨CoverVertex.fromSecond⟩ CoverVertex.nonempty_hom_or CoverVertex.nonempty_hom_overlap hl hi
    n).of_isEquivalenceOver (maps _ Z).property (diagramStack _ Z).property φ hφ

end LanglandsStatement

end
