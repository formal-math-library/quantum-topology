import Canon.Lemmas.ComplementaryLemmas.Picard.ConnectedBase
import Canon.Lemmas.ClassicalLanglands.Picard.GroupScheme.AllDegrees
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.KeepsPoints
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Proofs.UniversalMaps
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.LinePoints
import Canon.Lemmas.LanglandsStatement.StackLine.AffineBundles
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.DegreeCoordinates

/-!
# The derived Picard stack of a curve

A line bundle on a smooth projective curve is given by its class, a point of the Picard scheme, and
its value at a rational point, a line.  So the derived stack of the Picard stack is the product of
those of the Picard scheme and of the prestack of lines, and line bundles are its points over
ordinary algebras.

See more: Kleiman, *The Picard scheme*, Section 9.2.

## Main results

* `LanglandsStatement.exists_picardCoordinates`
-/

noncomputable section

universe u

open CategoryTheory SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement

open ClassicalLanglands ClassicalPrestack SatakeTheory.Tori LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}

/-- The derived stack of a scheme has its points over ordinary algebras. -/
theorem keepsPoints_schemePrestack {W : Over (Spec (CommRingCat.of k))}
    {β : (schemePrestack W).toPrestack ⟶ Z} (hβ : IsUniversalMapTo IsDerivedStack β.hom) :
    KeepsPoints β :=
  isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k)
    ((schemePrestack W).toPrestackUnit ≫ β.hom) (isUniversalMapTo_toPrestackUnit_comp_iff.2 hβ)

variable [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]

/-- **The derived Picard stack of a curve** is the product of the derived stacks of a smooth group
scheme and of the prestack of lines, and has the line bundles as points over ordinary algebras. -/
theorem exists_picardCoordinates {j : (linePrestack k).toPrestack ⟶ Z}
    (hj : IsUniversalMapTo IsDerivedStack j.hom) :
    ∃ (W : Over (Spec (CommRingCat.of k))) (_ : GrpObj W) (_ : AlgebraicGeometry.Smooth W.hom)
      (F : Prestack k) (η : (schemeOrdinaryPoints k).obj W ⟶ F.obj)
      (κ : (picardPrestack X).toPrestack ⟶ Prestack.prod F Z),
      IsUniversalMapTo IsDerivedStack η ∧ IsUniversalMapTo IsDerivedStack κ.hom ∧
        KeepsPoints κ := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨x⟩ := ComplementaryLemmas.Picard.nonempty_unit_hom (X := X)
  obtain ⟨W, hW, hs, ⟨ρ⟩⟩ := C.exists_smooth_groupScheme x
  obtain ⟨α, hα⟩ := picardStack_isEquivalentTo_discreteProd x (surjective_app_snd_left x) ρ
  obtain ⟨F, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack (schemePrestack W).toPrestack.obj
  let β : (schemePrestack W).toPrestack ⟶ (⟨F, hη.1⟩ : Prestack k) := ObjectProperty.homMk η
  obtain ⟨h₁, h₂, hD⟩ := fullyFaithful_comp_timesGmPair (hF := isGroupoid_picardPoints X)
    (Pseudofunctor.StrongTrans.compLeft (algSpec (CommRingCat.of k)).rightOp.toPseudofunctor α)
      fun R => hα _
  have hg := reachesPoints_toLines_gmLine k
  exact ⟨W, hW, hs, _, (schemePrestack W).toPrestackUnit ≫ β.hom, _,
    isUniversalMapTo_toPrestackUnit_comp_iff.2 hη,
    isUniversalMapTo_toPrestackMap_comp _ hD (isUniversalMapTo_prodLift (β := β) hη
      (isUniversalMapTo_toPrestackMap_comp (gmLine k).toLines hg hj)),
    @KeepsPoints.toPrestackMap_comp _ _ _ _ _ _ ((keepsPoints_schemePrestack (β := β) hη).prodLift
      (KeepsPoints.toPrestackMap_comp (isEquivalence_toClassicalPoints_lines hj)
        (gmLine k).toLines hg)) _ h₁ h₂ hD⟩

end LanglandsStatement

end
