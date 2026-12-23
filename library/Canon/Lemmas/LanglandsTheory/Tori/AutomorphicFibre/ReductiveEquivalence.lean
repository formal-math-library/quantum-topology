import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.Equivalence

/-!
# Half-twisted crystals on bundles for a reductive group

For a connected reductive group on a smooth projective curve the half-twisted crystals on bundles
are the fibre of the automorphic family over the module without labels.

## Main results

* `LanglandsTheory.isEquivalence_fromBunSheaves_of_isReductive`
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement SSet
open LanglandsSpectral (globalProjection)

namespace LanglandsTheory

/-- **The half-twisted crystals on bundles are the fibre of the automorphic family over the module
without labels** for a connected reductive group. -/
theorem isEquivalence_fromBunSheaves_of_isReductive {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L)
    (hχ : IsDetRatio χ) : IsEquivalence (globalAutomorphicFamily.fromBunSheaves χ hχ) := by
  have := quasicategory_dgAlgebra k
  have := LanglandsSpectral.quasicategory_moduleBase k
  have : InnerFibration (globalProjection χ hχ) :=
    LanglandsSpectral.innerFibration_proj_of_leftFibration _ _
      (LanglandsSpectral.leftFibrations_globalOperations χ hχ
        ((leftFibrations_chains hH).2 L χ hχ))
      (isCoCartesianFibration_moduleFamilyProj k)
      (LanglandsSpectral.hasPartitionExtensions_moduleFamilyProj k)
  exact isEquivalence_fromBunSheaves χ hχ

end LanglandsTheory
