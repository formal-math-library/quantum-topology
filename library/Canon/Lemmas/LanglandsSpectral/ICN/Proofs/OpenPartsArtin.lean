import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.AtlasOverChart
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.CoveredChartBaseChange
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenParts

/-!
# Atlases of the stacks over the bundles met by a chart

Let a chart of the bundles met reach each of them after an étale covering, and let the base
changes to it of forgetting the polar part and of the bundle of a connection with poles be affines
of algebras smooth over it, in the stacks of all bundles. Then the bundles with a polar part and
with a connection with poles over the bundles met form smooth Artin stacks, with those affines as
atlases, and forgetting the polar part is smooth, schematic and separated there.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.PoleChart.isArtinStack_openPolar`, `isArtinStack_openPole`
* `LanglandsSpectral.PoleChart.openPolarPart_openForget`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat
open AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral.PoleChart

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (P : PoleChart X) {Z : DerivedGeometry.Prestack k} {ι : Type (u + 1)}
  {u : ι → (P.bundleStack Z).points _⦋0⦌}

/-- The chart of a covered bundle in the stack of all bundles. -/
abbrev wholePoint (x : DiscretePoint (P.openBundles Z u).proj) :
    DiscretePoint (P.bundleStack Z).proj :=
  x.map (p' := (P.bundleStack Z).proj)
    (coveredPartι (D := P.bundleStack Z) (W := P.bundleStack Z) (𝟙 _) u).left rfl

/-- Forgetting the polar part, as a map of prestacks. -/
abbrev forgetPolarHom : P.polarStack Z ⟶ P.bundleStack Z :=
  ObjectProperty.homMk (P.forgetPolar Z)

/-- The bundle of a connection with poles, as a map of prestacks. -/
abbrev poleBundleHom : P.poleStack Z ⟶ P.bundleStack Z :=
  ObjectProperty.homMk (P.polarPart Z ≫ P.forgetPolar Z)

omit [CharZero k] in
/-- The polar part followed by forgetting it is the bundle, over the bundles met. -/
theorem openPolarPart_openForget :
    P.openPolarPart Z u ≫ P.openForget Z u =
      ObjectProperty.homMk (coveredPartMap (r := P.polarPart Z ≫ P.forgetPolar Z)
        (r' := 𝟙 (P.bundleStack Z).obj) (u := u) (P.polarPart Z ≫ P.forgetPolar Z)
          (Category.comp_id _)) := by
  refine ObjectProperty.hom_ext _ ?_
  refine (cancel_mono (coveredPartι (D := P.bundleStack Z) (W := P.bundleStack Z) (𝟙 _) u)).1 ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (coveredPartMap_ι (P.forgetPolar Z) (Category.comp_id _)))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (coveredPartMap_ι (P.polarPart Z) rfl))).trans ((Category.assoc _ _ _).trans ?_)
  exact (coveredPartMap_ι (P.polarPart Z ≫ P.forgetPolar Z) (Category.comp_id _)).symm

variable (hd : IsDerivedStack Z.obj) (x : DiscretePoint (P.openBundles Z u).proj)
  (hcov : ∀ y : (P.openBundles Z u).points _⦋0⦌,
    ∃ (y' : (P.openBundles Z u).points _⦋0⦌) (c : SSet.Edge y y'),
      (P.openBundles Z u).proj.app _ c.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge x.pt y'))

include hd hcov in
/-- **The bundles with a polar part over the bundles met** form a smooth Artin stack, with the
affine over the chart as atlas, and forgetting the polar part is smooth schematic and separated. -/
theorem isArtinStack_openPolar [Algebra.Smooth k x.R] (hx : IsSmoothPoint (P.openBundles Z u) x.pt)
    (q : DiscretePoint (chartBaseChange (P.wholePoint x) P.forgetPolarHom).hom)
    (hq : IsStronglyInitial q.pt)
    (e : SSet.Edge (DiscretePoint.identity (P.wholePoint x)).pt
      ((pullback.fst (chartMap (P.bundleStack Z) (P.wholePoint x).pt)
        (Hom.points (pathReplacement.proj P.forgetPolarHom))).app _ q.pt))
    (he : (DiscretePoint.hom (x := DiscretePoint.identity (P.wholePoint x))
      (y := q.map (pullback.fst (chartMap (P.bundleStack Z) (P.wholePoint x).pt)
        (Hom.points (pathReplacement.proj P.forgetPolarHom))) rfl) e).hom.toRingHom.Smooth) :
    IsArtinStack (P.openPolar Z u) ∧ IsSmoothStack (P.openPolar Z u) ∧
      (∃ y : DiscretePoint (P.openPolar Z u).proj, Algebra.Smooth k y.R ∧
        IsSmoothAtlas (P.openPolar Z u) (fun _ : PUnit.{u + 2} => y.pt) ∧
        ∀ z : (P.openPolar Z u).points _⦋0⦌,
          ∃ (z' : (P.openPolar Z u).points _⦋0⦌) (c : SSet.Edge z z'),
            (P.openPolar Z u).proj.app _ c.edge ∈ etaleCoverings k ∧
              Nonempty (SSet.Edge y.pt z')) ∧
      IsSmoothSchematic (P.openForget Z u) ∧ IsSeparatedMap (P.openForget Z u) := by
  obtain ⟨q', hq', e', he'⟩ := exists_isStronglyInitial_chartBaseChange_coveredPart
    P.forgetPolarHom u x q hq e he
  obtain ⟨hA, hS, y, hy, hat, hc, -⟩ := isArtinStack_over_chart (P.openForget Z u)
    (P.isDerivedStack_openParts u hd).2.2 x hx q' hq' e' he' hcov
  exact ⟨hA, hS, ⟨y, hy, hat, hc⟩, isSmoothSchematic_isSeparatedMap_of_chart (P.openForget Z u)
    (P.isDerivedStack_openParts u hd).2.2 (P.isDerivedStack_openParts u hd).1 x q' hq' e' he' hcov⟩

include hd hcov in
/-- **The bundles with a connection with poles over the bundles met** form a smooth Artin stack,
with the affine over the chart as atlas; a connection with poles on a bundle that the chart maps to
receives a map from that affine. -/
theorem isArtinStack_openPole [Algebra.Smooth k x.R] (hx : IsSmoothPoint (P.openBundles Z u) x.pt)
    (q : DiscretePoint (chartBaseChange (P.wholePoint x) P.poleBundleHom).hom)
    (hq : IsStronglyInitial q.pt)
    (e : SSet.Edge (DiscretePoint.identity (P.wholePoint x)).pt
      ((pullback.fst (chartMap (P.bundleStack Z) (P.wholePoint x).pt)
        (Hom.points (pathReplacement.proj P.poleBundleHom))).app _ q.pt))
    (he : (DiscretePoint.hom (x := DiscretePoint.identity (P.wholePoint x))
      (y := q.map (pullback.fst (chartMap (P.bundleStack Z) (P.wholePoint x).pt)
        (Hom.points (pathReplacement.proj P.poleBundleHom))) rfl) e).hom.toRingHom.Smooth) :
    IsArtinStack (P.openPole Z u) ∧ IsSmoothStack (P.openPole Z u) ∧
      ∃ y : DiscretePoint (P.openPole Z u).proj, Algebra.Smooth k y.R ∧
        IsSmoothAtlas (P.openPole Z u) (fun _ : PUnit.{u + 2} => y.pt) ∧
        (∀ z : (P.openPole Z u).points _⦋0⦌,
          ∃ (z' : (P.openPole Z u).points _⦋0⦌) (c : SSet.Edge z z'),
            (P.openPole Z u).proj.app _ c.edge ∈ etaleCoverings k ∧
              Nonempty (SSet.Edge y.pt z')) ∧
        ∀ z : (P.openPole Z u).points _⦋0⦌,
          Nonempty (SSet.Edge x.pt
            ((Hom.points (P.openPolarPart Z u ≫ P.openForget Z u)).app _ z)) →
          Nonempty (SSet.Edge y.pt z) := by
  rw [P.openPolarPart_openForget]
  obtain ⟨q', hq', e', he'⟩ := exists_isStronglyInitial_chartBaseChange_coveredPart
    P.poleBundleHom u x q hq e he
  exact isArtinStack_over_chart _ (P.isDerivedStack_openParts u hd).2.1 x hx q' hq' e' he' hcov

end LanglandsSpectral.PoleChart

end
