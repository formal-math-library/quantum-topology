import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ChartPresentation
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.LocalSystemsAtlas
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenPartsArtin

/-!
# Quasi-smoothness from a chart and its base changes

Let one chart of the bundles met by a family reach each of them after an étale covering, let the
base changes to it of forgetting the polar part and of the bundle of a connection with poles be
affines of algebras smooth over it, and let local systems be the zero locus of the polar part.
Then local systems are presented as a zero locus, so are quasi-smooth, and they have one affine
atlas with smooth charts at their points over fields.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.PoleChart.isZeroLocusStack_localSystems_of_baseChanges`
* `LanglandsSpectral.PoleChart.exists_isSmoothAtlas_localSystems_of_baseChanges`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory
open Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open LanglandsStatement

namespace LanglandsSpectral.PoleChart

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {P : PoleChart X} {Z : DerivedGeometry.Prestack k}
  {u : PUnit.{u + 2} → (P.bundleStack Z).points _⦋0⦌}
  (h : P.MeetsLocalSystems Z u) (hG : InfinityCat.IsEquivalence (P.toZeroLocus Z).left)
  (hd : IsDerivedStack Z.obj) (x : DiscretePoint (P.openBundles Z u).proj)
  (hcov : ∀ y : (P.openBundles Z u).points _⦋0⦌,
    ∃ (y' : (P.openBundles Z u).points _⦋0⦌) (c : SSet.Edge y y'),
      (P.openBundles Z u).proj.app _ c.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge x.pt y'))
  (hx : IsSmoothPoint (P.openBundles Z u) x.pt)
  (hat : IsSmoothAtlas (P.openBundles Z u) fun _ : PUnit.{u + 2} => x.pt)
  [Algebra.Smooth k x.R]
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
      (Hom.points (pathReplacement.proj P.poleBundleHom))) rfl) eU).hom.toRingHom.Smooth)

include h hG hd hcov hx hat hqV heV hqU heU

/-- **Local systems are a zero locus**, from a chart and its base changes. -/
theorem isZeroLocusStack_localSystems_of_baseChanges
    (hA : IsArtinStack (P.openBundles Z u)) (hS : IsSmoothStack (P.openBundles Z u))
    (hlaft : IsLocallyAlmostOfFiniteType (P.openBundles Z u) ∧
      IsLocallyAlmostOfFiniteType (P.openPole Z u) ∧
      IsLocallyAlmostOfFiniteType (P.openPolar Z u)) :
    IsZeroLocusStack (localSystems X Z) := by
  obtain ⟨hAV, -, ⟨v, -, hv, -⟩, hsm, hsep⟩ :=
    P.isArtinStack_openPolar hd x hcov hx qV hqV eV heV
  obtain ⟨hAU, hSU, y, -, hy, -, -⟩ := P.isArtinStack_openPole hd x hcov hx qU hqU eU heU
  refine isZeroLocusStack_localSystems_of_openPresentation h hG ?_ hS hSU hsm hsep
  rintro W (rfl | rfl | rfl)
  exacts [⟨hA, hlaft.1, _, hat⟩, ⟨hAU, hlaft.2.1, _, hy⟩, ⟨hAV, hlaft.2.2, _, hv⟩]

/-- **Local systems have a one-element atlas and smooth charts at their points over fields**,
from a chart that their bundles over fields receive maps from and its base changes. -/
theorem exists_isSmoothAtlas_localSystems_of_baseChanges
    (hfields : ∀ w : DiscretePoint
        ((restrictToDiagram P.bundleDiagram Z).left ≫ (P.bundleStack Z).proj), IsField w.R →
      Nonempty (SSet.Edge
        ((coveredPartι (D := P.bundleStack Z) (W := P.bundleStack Z) (𝟙 _) u).left.app _ x.pt)
        ((restrictToDiagram P.bundleDiagram Z).left.app _ w.pt))) :
    (∃ v : PUnit.{u + 2} → (localSystems X Z).points _⦋0⦌, IsSmoothAtlas (localSystems X Z) v) ∧
      ∀ (t : (localSystems X Z).points _⦋0⦌) (K : CommAlgCat.{u} k), IsField K →
        (localSystems X Z).proj.app _ t = constantVertex K →
        ∀ w : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌,
          Nonempty (hoObj w.1.1 ≅ hoObj t) →
            Nonempty (SmoothChartAt (localSystems X Z) w) := by
  obtain ⟨hAV, -, -, -, -⟩ := P.isArtinStack_openPolar hd x hcov hx qV hqV eV heV
  obtain ⟨-, -, y, -, hy, -, hxy⟩ := P.isArtinStack_openPole hd x hcov hx qU hqU eU heU
  exact exists_isSmoothAtlas_localSystems_and_chartAt h hG hat hy hAV.2.1 hxy hfields

end LanglandsSpectral.PoleChart

end
