import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.KeepsPoints
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.Proofs.DiagramPoints
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.LinePoints
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.BundleSections
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.ChartSections
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.CoverGeneration

/-!
# The points over ordinary algebras of maps from a curve to the stack of lines

The map of the tautological line on `Pic × X` identifies the line bundles on `X_R` with the maps
from `X` to the stack of lines over `R`.

## Main results

* `DerivedGeometry.ClassicalPrestack.KeepsPoints.of_isWeakEquivalence`
* `LanglandsStatement.keepsPoints_of_line`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet SSet.ArrowRetraction AlgebraicGeometry
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open ClassicalLanglands SatakeTheory.DerivedFoundations LanglandsSpectral

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {V : ClassicalPrestack k} {Z : Prestack k}

/-- **A map that is a weak equivalence on the fibres over ordinary algebras keeps points.** -/
theorem KeepsPoints.of_isWeakEquivalence {β : V.toPrestack ⟶ Z}
    (h : ∀ c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌,
      HigherCat.IsWeakEquivalence (mapOver.fibrePushforward
        (P := Over.mk V.pointsProjection) (F := Z.obj) (V.toPrestackUnit ≫ β.hom).left
        (Over.w (V.toPrestackUnit ≫ β.hom))
        (rfl : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) c = _))) :
    KeepsPoints β := by
  have hp := V.leftFibrations_pointsProjection
  have hZ := SatakeTheory.DerivedFoundations.isPullback_classicalPoints (Y := Z.obj)
  have hq : leftFibrations (classicalPointsProjection Z.obj) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hZ Z.property
  let f : Over.mk V.pointsProjection ⟶ Over.mk (classicalPointsProjection Z.obj) :=
    Over.homMk (toClassicalPoints (V.toPrestackUnit ≫ β.hom)) rfl
  have := hp.innerFibration
  have := hq.innerFibration
  have : SSet.Quasicategory V.points := quasicategory_of_innerFibration V.pointsProjection
  have := quasicategory_of_innerFibration (classicalPointsProjection Z.obj)
  have he : IsEquivalenceOver V.pointsProjection (classicalPointsProjection Z.obj)
      (toClassicalPoints (V.toPrestackUnit ≫ β.hom)) :=
    isEquivalenceOver_of_isWeakEquivalence_fibres (X := Over.mk V.pointsProjection)
      (Y := Over.mk (classicalPointsProjection Z.obj)) hp hq f fun c => ?_
  · exact he.isEquivalence
  let w := animatedAlgebras.ofAlgebraFunctor k
  have sq : IsPullback (pullback.fst (classicalPointsProjection Z.obj) (SSet.const (X := Δ[0]) c) ≫
      (classicalPointsInclusion Z.obj).left) (pullback.snd _ _) Z.obj.hom
      (SSet.const (X := Δ[0]) c ≫ w) :=
    ((IsPullback.of_hasPullback (classicalPointsProjection Z.obj)
      (SSet.const (X := Δ[0]) c)).flip.paste_vert hZ.flip).flip
  let e := sq.isoPullback ≪≫ pullback.congrHom rfl (SSet.const_comp c w)
  refine HigherCat.IsWeakEquivalence.of_comp_right (HigherCat.isWeakEquivalence_of_isIso e.hom) ?_
  refine (congrArg HigherCat.IsWeakEquivalence (pullback.hom_ext ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))).mpr (h c)
  simp only [e, Iso.trans_hom, pullback.congrHom_hom, pullback.map, Category.assoc,
    pullback.lift_fst, Category.comp_id, sq.isoPullback_hom_fst, overFibreMap]
  exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    (pullback.lift_fst _ _ _).symm)

end DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Z : Prestack k}

/-- **Line bundles on a curve are the maps to the stack of lines** over ordinary algebras. -/
theorem keepsPoints_of_line {j : (linePrestack k).toPrestack ⟶ Z}
    (hj : IsUniversalMapTo IsDerivedStack j.hom)
    {β : (picardPrestack X).toPrestack ⟶ maps (schemePrestack X).toPrestack Z}
    (hβ : AreNaturallyEquivalentOver Z.proj
      ((toPrestackProd (picardPrestack X) (schemePrestack X)).hom ≫ uncurry β.hom).left
      ((fibreLine X).classify j).hom.left) : KeepsPoints β := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨ρ, hρ, hρc⟩ := exists_transport (schemePrestack X).toPrestack.property
  have hE := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hf := isPointFamily_of_line (coverPoints C) (hρ := hρ) hρc (fibreLine X) j hβ
  refine .of_isWeakEquivalence (isWeakEquivalence_fibrePushforward_of_fibreFamily fun R =>
    hf.isWeakEquivalence_familyAt (chartLines_comp C) R _
      Functor.Fiber.fiberInclusion_comp_eq_const hE (fun _ => inferInstance)
      (schemePrestack X).toPrestack.property hρc (fun s => ?_)
      (KeepsPoints.isWeakEquivalence (isEquivalence_toClassicalPoints_lines hj))
      (isEquivalence_curried_chartLines C R))
  have hV := isDerivedStack_mappingFibration_of_isEquivalence (Z := Over.mk (sliceEnd s)) hE
    (leftFibrations_sliceEnd s) hj.2.1
  exact (isLocalAlong_coverPoints C hV).comp ((schemePrestack X).isLocalAlong_toPrestackUnit hV.1)

end LanglandsStatement

end
