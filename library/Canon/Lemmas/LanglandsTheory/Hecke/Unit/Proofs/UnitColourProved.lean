import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColourClass
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.TrivialBijective
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitImageIdempotent
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitImageSquare
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.InjectiveTriplesUnit
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitPairTensor

/-!
# The unit colour acts as the projection

The value of a Satake functor on the trivial representations has an idempotent class along the
unit section and on trivial modifications, as its universal map is invertible where the first of
two steps is trivial.  With its unit and injective triples the unit colour with one label acts as
the projection.

See more: Gaitsgory's outline for GL(2), on spherical units.

## Main results

* `LanglandsTheory.actsAsProjection_satakeFamily_unitColour_of_hasUnitValues`
* `LanglandsTheory.actsAsProjection_satakeFamily_unitColour_of_isSatakeMap`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}

/-- **The unit colour with one label acts as the projection**, given the values of a Satake functor
at the trivial representations. -/
theorem actsAsProjection_satakeFamily_unitColour_of_hasUnitValues
    (hH : HopfAlgebra.IsReductive k H) (hS : UnitAssociative.HasUnitValues P S) (hχ : IsDetRatio χ)
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) :
    ActsAsProjection (satakeFamily_colours_proj hχ hS.1) 0
      (sectionColour (unitRepresentations X BG) (unitRepresentations_proj X BG)
        (heckeObject 0)) := by
  have : Flat (hopfGroup k H).hom := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k H)))
  have : LocallyOfFinitePresentation (hopfGroup k H).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2
        (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
  have htriples := UnitAssociative.hasInjectiveTriples_of_hasUnitValues hS hH
  have hW := leftFibrations_localPoints hL
  exact actsAsProjection_satakeFamily_unitColour hH hχ hS hG hL hA htriples
    (sheafClass_trivialValue_unitColour_eq_one hH hχ hS hG htriples
      (UnitAssociative.hasUnitTriples_of_hasUnitValues hS hH)
      (sheafClass_mul_self_unitCrystal_of_values hH hS (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) hW
        (UnitAssociative.isInvertibleEdge_valueEdgeAt_unitImage
          (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) hW hH
          hS htriples))
      (sheafClass_mul_self_unitImage hχ hG (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) hW hH hS htriples))
    fun h₀ hM hN => bijective_sheafPullback_trivialFibreMap χ hχ 0 hG hH h₀ hM hN

/-- **The unit colour with one label acts as the projection** for every Satake functor. -/
theorem actsAsProjection_satakeFamily_unitColour_of_isSatakeMap {Hd : Type u} [CommRing Hd]
    [HopfAlgebra k Hd] {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hH : HopfAlgebra.IsReductive k H)
    (hS : IsSatakeMap P Pd η S) (hχ : IsDetRatio χ)
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) :
    ActsAsProjection (satakeFamily_colours_proj hχ hS.1) 0
      (sectionColour (unitRepresentations X BG) (unitRepresentations_proj X BG)
        (heckeObject 0)) :=
  actsAsProjection_satakeFamily_unitColour_of_hasUnitValues hH hS.hasSatakeValues.hasUnitValues hχ
    hG hL hA

end LanglandsTheory

end
