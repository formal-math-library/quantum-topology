import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenPartsArtin
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SmoothSchematicChart
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ZeroLocusTransfer
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineCancellation
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ZeroLocusPerfect

/-!
# Local systems over a perfect stack of bundles are perfect

When local systems are the zero locus of the polar part over the bundles met by a family, and the
bundles with a connection with poles and those with a polar part form Artin stacks affine over
these bundles, local systems form a perfect Artin stack as soon as these bundles do.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10; Ben-Zvi–Francis–Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.21.

## Main results

* `LanglandsSpectral.PoleChart.isPerfectArtinStack_localSystems_of_openPresentation`
* `LanglandsSpectral.PoleChart.isPerfectArtinStack_localSystems_of_baseChanges`: the same, with
  affineness read off the base changes to one chart of the bundles met.
-/

universe u

open CategoryTheory CategoryTheory.Limits DerivedGeometry InfinityCat LanglandsStatement
open AlgebraicGeometry
open DerivedGeometry.Prestack
open SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace LanglandsSpectral.PoleChart

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {P : PoleChart X} {Z : Prestack k} {ι : Type (u + 1)}
  {u : ι → (P.bundleStack Z).points _⦋0⦌}

/-- **Local systems with such a presentation are perfect.** -/
theorem isPerfectArtinStack_localSystems_of_openPresentation (h : P.MeetsLocalSystems Z u)
    (hG : InfinityCat.IsEquivalence (P.toZeroLocus Z).left)
    (hB : IsPerfectArtinStack (P.openBundles Z u)) (hU : IsArtinStack (P.openPole Z u))
    (hV : IsArtinStack (P.openPolar Z u))
    (hpolar : IsAffineMorphism (Hom.points (P.openForget Z u)))
    (hpole : IsAffineMorphism (Hom.points (P.openPolarPart Z u ≫ P.openForget Z u))) :
    IsPerfectArtinStack (localSystems X Z) :=
  isPerfectArtinStack_of_fibreProduct (P.openZero Z u) (P.openPolarPart Z u) hB hU hV
    (isAffineMorphism_pathReplacement_proj _ _ hpolar hpole) (openToZeroLocus h)
    (isEquivalence_openToZeroLocus h hG)

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Perfectness from the base changes to one chart.** -/
theorem isPerfectArtinStack_localSystems_of_baseChanges (h : P.MeetsLocalSystems Z u)
    (hG : InfinityCat.IsEquivalence (P.toZeroLocus Z).left)
    (hB : IsPerfectArtinStack (P.openBundles Z u))
    (hd : IsDerivedStack Z.obj) (x : DiscretePoint (P.openBundles Z u).proj)
    [Algebra.Smooth k x.R] (hx : IsSmoothPoint (P.openBundles Z u) x.pt)
    (hcov : ∀ y : (P.openBundles Z u).points _⦋0⦌,
      ∃ (y' : (P.openBundles Z u).points _⦋0⦌) (c : SSet.Edge y y'),
        (P.openBundles Z u).proj.app _ c.edge ∈ etaleCoverings k ∧
          Nonempty (SSet.Edge x.pt y'))
    (qV : DiscretePoint (chartBaseChange (P.wholePoint x) P.forgetPolarHom).hom)
    (hqV : IsStronglyInitial qV.pt)
    (eV : SSet.Edge (DiscretePoint.identity (P.wholePoint x)).pt
      ((pullback.fst (chartMap (P.bundleStack Z) (P.wholePoint x).pt)
        (Hom.points (pathReplacement.proj P.forgetPolarHom))).app _ qV.pt))
    (heV : (DiscretePoint.hom (x := DiscretePoint.identity (P.wholePoint x))
      (y := qV.map (pullback.fst (chartMap (P.bundleStack Z) (P.wholePoint x).pt)
        (Hom.points (pathReplacement.proj P.forgetPolarHom))) rfl) eV).hom.toRingHom.Smooth)
    (qU : DiscretePoint (chartBaseChange (P.wholePoint x) P.poleBundleHom).hom)
    (hqU : IsStronglyInitial qU.pt)
    (eU : SSet.Edge (DiscretePoint.identity (P.wholePoint x)).pt
      ((pullback.fst (chartMap (P.bundleStack Z) (P.wholePoint x).pt)
        (Hom.points (pathReplacement.proj P.poleBundleHom))).app _ qU.pt))
    (heU : (DiscretePoint.hom (x := DiscretePoint.identity (P.wholePoint x))
      (y := qU.map (pullback.fst (chartMap (P.bundleStack Z) (P.wholePoint x).pt)
        (Hom.points (pathReplacement.proj P.poleBundleHom))) rfl) eU).hom.toRingHom.Smooth) :
    IsPerfectArtinStack (localSystems X Z) := by
  obtain ⟨hdW, hdU, hdV⟩ := P.isDerivedStack_openParts u hd
  obtain ⟨q, hq, e, he⟩ := exists_isStronglyInitial_chartBaseChange_coveredPart
    P.forgetPolarHom u x qV hqV eV heV
  have hV := isAffineMorphismWith_of_chart (P.openForget Z u) hdV hdW x q hq e he hcov
  obtain ⟨q', hq', e', he'⟩ := exists_isStronglyInitial_chartBaseChange_coveredPart
    P.poleBundleHom u x qU hqU eU heU
  have hU : IsAffineMorphismWith (P.openBundles Z u).proj {e | animatedAlgebras.IsSmooth e}
      (Hom.points (P.openPolarPart Z u ≫ P.openForget Z u)) := by
    rw [P.openPolarPart_openForget]
    exact isAffineMorphismWith_of_chart _ hdU hdW x q' hq' e' he' hcov
  exact isPerfectArtinStack_localSystems_of_openPresentation h hG hB
    (P.isArtinStack_openPole hd x hcov hx qU hqU eU heU).1
    (P.isArtinStack_openPolar hd x hcov hx qV hqV eV heV).1
    (fun z => (hV.exists_initial z).imp fun _ hz => hz.1)
    (fun z => (hU.exists_initial z).imp fun _ hz => hz.1)

end LanglandsSpectral.PoleChart

end
