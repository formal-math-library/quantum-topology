import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.DirectImageSupport

/-!
# Lower bounds for the degrees of complexes on open substacks

If the cohomology of a complex vanishes on an open substack in small degrees, then so does that of
its derived direct image under a smooth map.

## Main results

* `FurtherNotions.WebsterWilliamson.isGE_openRestriction_iff`
* `FurtherNotions.WebsterWilliamson.isZero_restriction_derivedChartImage`: direct images.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The restriction of a complex to an open substack has no cohomology in small degrees if and only
if the cohomology of the complex vanishes there. -/
theorem isGE_openRestriction_iff {U : OpenPart S} {K : Plus (Charts.WeilSheaf S F R)} {n : ℤ} :
    ((openRestriction F R U).mapDerivedPlus.obj K).IsGE n ↔
      ∀ j < n, IsZero ((Charts.restriction F R U).obj ((Plus.homologyFunctor _ j).obj K)) := by
  rw [← Plus.isGE_ι_obj_iff, isGE_iff]
  refine forall₂_congr fun j _ ↦ ?_
  let e := ((openRestriction F R U).mapDerivedPlusHomologyIso j).app K
  exact ⟨fun h ↦ (IsZero.iff_id_eq_zero _).2 ((openSheaves F R U).map_injective
    ((h.of_iso e.symm).eq_of_src _ _)), fun h ↦ ((openSheaves F R U).map_isZero h).of_iso e⟩

variable {φ : Map S T} (hφ : φ.IsSmooth) {V : OpenPart T} {K : Plus (Charts.WeilSheaf S F R)}
  {n : ℤ}

/-- If the cohomology of a complex vanishes in small degrees on the preimage of an open substack,
then that of its derived direct image vanishes on the open substack. -/
theorem isZero_restriction_derivedChartImage (hK : ∀ j < n, IsZero
      ((Charts.restriction F R (openPreimage φ V)).obj ((Plus.homologyFunctor _ j).obj K)))
    {j : ℤ} (hj : j < n) : IsZero ((Charts.restriction F R V).obj ((Plus.homologyFunctor _ j).obj
      ((QuotientStack.inverseImage hφ R).rightAdjoint.rightDerivedFunctorPlus.obj K))) := by
  obtain ⟨e⟩ := nonempty_derivedChartImage_restriction_iso F hφ V R
  let G := (QuotientStack.inverseImage (F := F) (hφ.openMap V) R).rightAdjoint
  have : (((openRestriction F R (openPreimage φ V)).mapDerivedPlus ⋙
      G.rightDerivedFunctorPlus).obj K).IsGE n :=
    isGE_rightDerivedFunctorPlus G (isGE_openRestriction_iff.2 hK)
  exact isGE_openRestriction_iff.1 (Plus.TStructure.t.isGE_of_iso (e.symm.app K) n) j hj

end FurtherNotions.WebsterWilliamson
