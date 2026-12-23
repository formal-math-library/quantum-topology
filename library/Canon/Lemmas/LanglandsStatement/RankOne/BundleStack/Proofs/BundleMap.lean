import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.TorusReductive
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.UniversalPoints
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.BundlePoints
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.CoordinateDeformations
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.CoverStack
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.PicardCoordinates
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.PairClasses

/-!
# Maps from a curve to the stack of lines are line bundles

For a smooth projective curve `X` the derived stack of the Picard stack is the prestack of maps from
`X` to the stack of lines.  The universal map is that of the tautological line on `Pic × X`.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2; Kleiman, *The Picard
scheme*.

## Main results

* `LanglandsStatement.exists_bundleMap`
-/

universe u

open CategoryTheory Limits SSet AlgebraicGeometry InfinityCat InfinityCat.mappingFibration
open DerivedGeometry DerivedGeometry.ClassicalPrestack ClassicalLanglands LanglandsSpectral

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {V Y : ClassicalPrestack k} {Z : Prestack k}

/-- The map of pairs of a map to a mapping prestack, followed by the evaluation. -/
theorem toPrestackPairs_comp_eval (β : V.toPrestack ⟶ LanglandsStatement.maps Y.toPrestack Z) :
    (toPrestackPairs β Y).hom ≫ eval Y.toPrestack.obj Z.obj =
      (toPrestackProd V Y).hom ≫ uncurry β.hom := by
  refine (congrArg (· ≫ eval Y.toPrestack.obj Z.obj) (Over.OverMorphism.ext ?_)).trans
    (Category.assoc _ _ _)
  refine pullback.hom_ext ?_ ?_
  · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm)
    exact (congrArg (· ≫ β.hom.left) (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _)
  · exact (pullback.lift_snd _ _ _).trans (((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).symm)

end DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] {Z : Prestack k}

/-- **Maps from a curve to the stack of lines are line bundles**: the derived stack of the Picard
stack is the prestack of these maps, by the tautological line. -/
theorem exists_bundleMap {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    {j : (linePrestack k).toPrestack ⟶ Z} (hj : IsUniversalMapTo IsDerivedStack j.hom) :
    ∃ β : (picardPrestack X).toPrestack ⟶ maps (schemePrestack X).toPrestack Z,
      IsUniversalMapTo IsDerivedStack β.hom ∧ AreNaturallyEquivalentOver Z.proj
        (Prestack.Hom.points (toPrestackPairs β (schemePrestack X) ≫
          ObjectProperty.homMk (eval (schemePrestack X).toPrestack.obj Z.obj)))
        (Prestack.Hom.points ((fibreLine X).classify j)) := by
  have : Algebra.Smooth k (AddMonoidAlgebra k ℤ) :=
    (HopfAlgebra.isReductive_addMonoidAlgebra k ℤ).1
  have hl := (exists_classifyingData hζ).2.1
  obtain ⟨β, hβ⟩ := DiagramValues.exists_mapOfPairs ((fibreLine X).classify j)
  obtain ⟨W, _, _, F, η, κ, hη, hκ, h⟩ := exists_picardCoordinates X hj
  refine ⟨β, h.isUniversalMapTo (keepsPoints_of_line hj hβ) hκ
    (isDerivedStack_mappingPrestack _ Z hj.2.1) (isPostnikovLocal_group_prod hζ hη)
      (isPostnikovLocal_maps_curve X hj.2.1 hl) (injectiveOnShift_group_prod hζ hη)
      (injectiveOnShift_maps_curve X hj.2.1 hl fun n =>
        injectiveOnShift_classifyingStack hζ (Int.natCast_nonneg n)), ?_⟩
  exact (congrArg (fun f => AreNaturallyEquivalentOver Z.proj (CommaMorphism.left f)
    ((fibreLine X).classify j).hom.left) (toPrestackPairs_comp_eval β)).mpr hβ

end LanglandsStatement

end
