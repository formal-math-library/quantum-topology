import Canon.Lemmas.LanglandsSpectral.ICN.CoveredPartDeformations
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BundleChartCovering
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.CoveringFromDiscrete
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.GenericAtlas
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenParts

/-!
# The stack of bundles met by a chart is a smooth Artin stack

The bundles met by a chart over a smooth algebra, to which the families on two charts that it
meets lift étale locally, form a smooth Artin stack with that chart as atlas, once the chart's
self-intersection is the affine of an algebra smooth over it: every point has an edge from the
chart after an étale covering.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.PoleChart.exists_etaleCovering_edge_points`: the covering of all points.
* `LanglandsSpectral.PoleChart.isArtinStack_openBundles`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat
open AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat.mappingFibration

noncomputable section

namespace LanglandsSpectral.PoleChart

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X)
  {BG : DerivedGeometry.Prestack k} {c₀ : ChartFamily H P.C}

/-- **The chart reaches every bundle it meets** after an étale covering. -/
theorem exists_etaleCovering_edge_points (hl : IsPostnikovLocal BG.obj)
    (hinj : ∀ n : ℕ, InjectiveOnShift (P.bundleStack BG).obj (n + 1 : ℕ))
    (hloc : ∀ c : ChartFamily H P.C,
      (∀ q : PrimeSpectrum c.base, ∃ (c' : ChartFamily H P.C) (m : c ⟶ c') (_ : c₀ ⟶ c'),
        q ∈ Set.range (PrimeSpectrum.comap m.base.hom.toRingHom)) →
      ∃ (c' : ChartFamily H P.C) (m : c ⟶ c') (_ : c₀ ⟶ c'),
        m.base.hom.toRingHom.Etale ∧ m.base.hom.toRingHom.FaithfullyFlat)
    (f : Over.mk (nerveMap (ChartFamily.algebra H P.C) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ (diagramStack P.bundleDiagram BG).obj)
    (hf : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (familyAt (ChartFamily.algebra H P.C) R
        (Functor.Fiber.fiberInclusion (p := ChartFamily.algebra H P.C) (S := R))
        Functor.Fiber.fiberInclusion_comp_eq_const f))
    (x : DiscretePoint (P.openBundles BG
      (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))).proj)
    [Algebra.Smooth k x.R]
    (hx : (coveredPartι (D := P.bundleStack BG) (𝟙 _)
        (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))).left.app _ x.pt =
      f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))
    (y : (P.openBundles BG
      (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))).points _⦋0⦌) :
    ∃ (y' : (P.openBundles BG
        (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))).points _⦋0⦌)
      (c : SSet.Edge y y'),
      (P.openBundles BG
        (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))).proj.app _ c.edge ∈
          etaleCoverings k ∧ Nonempty (SSet.Edge x.pt y') :=
  exists_etaleCovering_edge_of_discretePoints (P.isPostnikovLocal_openParts _ hl).1
    (fun n => injectiveOnShift_coveredPart _ _ (hinj n)) x
    (fun z => P.exists_etaleCovering_edge_openBundles hloc f hf x.pt hx z) y

/-- **The bundles met by a chart form a smooth Artin stack** with the chart as atlas, when the
self-intersection of the chart is the affine of an algebra smooth over it. -/
theorem isArtinStack_openBundles (hd : IsDerivedStack BG.obj) (hl : IsPostnikovLocal BG.obj)
    (hinj : ∀ n : ℕ, InjectiveOnShift (P.bundleStack BG).obj (n + 1 : ℕ))
    (hloc : ∀ c : ChartFamily H P.C,
      (∀ q : PrimeSpectrum c.base, ∃ (c' : ChartFamily H P.C) (m : c ⟶ c') (_ : c₀ ⟶ c'),
        q ∈ Set.range (PrimeSpectrum.comap m.base.hom.toRingHom)) →
      ∃ (c' : ChartFamily H P.C) (m : c ⟶ c') (_ : c₀ ⟶ c'),
        m.base.hom.toRingHom.Etale ∧ m.base.hom.toRingHom.FaithfullyFlat)
    (f : Over.mk (nerveMap (ChartFamily.algebra H P.C) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ (diagramStack P.bundleDiagram BG).obj)
    (hf : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (familyAt (ChartFamily.algebra H P.C) R
        (Functor.Fiber.fiberInclusion (p := ChartFamily.algebra H P.C) (S := R))
        Functor.Fiber.fiberInclusion_comp_eq_const f))
    (x : DiscretePoint (P.openBundles BG
      (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))).proj)
    [Algebra.Smooth k x.R]
    (hx : (coveredPartι (D := P.bundleStack BG) (𝟙 _)
        (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))).left.app _ x.pt =
      f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))
    (q : DiscretePoint (pullback.fst (chartMap (P.openBundles BG _) x.pt)
        (chartMap (P.openBundles BG _) x.pt) ≫
      chartMap (P.openBundles BG _) x.pt ≫ (P.openBundles BG _).proj))
    (hq : IsStronglyInitial q.pt)
    (e : SSet.Edge (DiscretePoint.identity x).pt
      ((pullback.fst (chartMap (P.openBundles BG _) x.pt)
        (chartMap (P.openBundles BG _) x.pt)).app _ q.pt))
    (he : (DiscretePoint.hom (x := DiscretePoint.identity x)
      (y := q.map (pullback.fst (chartMap (P.openBundles BG _) x.pt)
        (chartMap (P.openBundles BG _) x.pt)) rfl) e).hom.toRingHom.Smooth) :
    IsArtinStack (P.openBundles BG
        (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))) ∧
      IsSmoothStack (P.openBundles BG
        (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))) ∧
      IsSmoothAtlas (P.openBundles BG
        (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀)))
        (fun _ : PUnit.{u + 2} => x.pt) ∧
      IsSmoothPoint (P.openBundles BG
        (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))) x.pt := by
  obtain ⟨hA, hat, hS⟩ := isArtinStack_of_chart (P.isDerivedStack_openParts _ hd).1 x q hq e he
    (P.exists_etaleCovering_edge_points hl hinj hloc f hf x hx)
  exact ⟨hA, hS inferInstance, hat, hat.1 PUnit.unit⟩

end LanglandsSpectral.PoleChart

end
