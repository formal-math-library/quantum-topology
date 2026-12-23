import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Orientation.Torsor.Proofs.EquivalentHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.Matching

/-!
# Equivalent systems along generic paths

Equivalent systems have isomorphic complexes at each path, so with independence of the path they
have isomorphic homology for generic pairs of paths (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, §4), the last clause of the invariance for one
manifold.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.holdsForGenericPath_equiv_of_areEquivalent`: generic
  pairs of paths.
* `FurtherProofs.DInvariant.HeegaardFloer.invariantOnOneManifold_of_signRatios`: invariance from
  the moves and the ratios. -/

open scoped Manifold ContDiff Polynomial

open Set FloerAnalysis FloerAnalysis.Orientation
  FurtherProofs.DInvariant.FloerAnalysis.Orientation

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)

variable (hframe : ∀ ⦃x y : D.Generator⦄
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y),
    ∃ (J : D.StructurePath) (r : StripRep (D.genus + 1 - 1) D.SymProduct)
      (b : StripBorder (D.genus + 1 - 1)),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧ r.IsOver φ ∧
        b.IsFraming (r.operator J) (stripSections (D.genus + 1 - 1))
          (stripTargets (D.genus + 1 - 1)) (stripForms (D.genus + 1 - 1)))
  (hratio : ∀ (or or₂ : D.Orientations) ⦃x y : D.Generator⦄
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y),
    ∃ ε : ℤˣ, HasSignRatio or or₂ φ ε)
  (hmul : ∀ (or or₂ : D.Orientations) ⦃x y z : D.Generator⦄
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
    (φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (y : D.SymProduct) z)
    (ε ε' : ℤˣ), HasSignRatio or or₂ φ ε → HasSignRatio or or₂ φ' ε' →
      HasSignRatio (x := x) (y := z) or or₂ (juxtapose φ φ') (ε * ε'))
  (hconst : ∀ (or or₂ : D.Orientations) ⦃x : D.Generator⦄
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x)
    (f : D.Surface → ℤ) (c : ℤ), FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = c) →
      HasSignRatio or or₂ φ 1)
  {G : Set D.Generator}
  (hjoin : ∀ x ∈ G, ∀ y ∈ G, Nonempty (WhitneyClass (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) (x : D.SymProduct) y))

omit [CompactSpace Y] in
include hframe hratio hmul hconst hjoin in
/-- **Equivalent systems have isomorphic homology for generic pairs of paths**, given the
independence of the path of some matching of the diagram with itself. -/
theorem holdsForGenericPath_equiv_of_areEquivalent {f : Flavour}
    (hself : ∃ m : D.Orientations → D.Orientations,
      D.HoldsForGenericPath fun J => D.HoldsForGenericPath fun J' => ∀ or : D.Orientations,
        Nonempty (D.integralHomology or J f G ≃ₗ[ℤ[X]] D.integralHomology (m or) J' f G))
    {or or₂ : D.Orientations} (h : D.AreEquivalent or or₂ G) :
    D.HoldsForGenericPath fun J => D.HoldsForGenericPath fun J₂ =>
      Nonempty (D.integralHomology or J f G ≃ₗ[ℤ[X]] D.integralHomology or₂ J₂ f G) := by
  obtain ⟨m, hm⟩ := hself
  refine AnalyticDiagram.holdsForGenericPath_mono hm fun J hJ =>
    AnalyticDiagram.holdsForGenericPath_mono hm fun J₂ hJ₂ => ?_
  obtain ⟨K, hK, hK₂⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and hJ hJ₂)
  obtain ⟨e⟩ := hK or
  obtain ⟨e'⟩ := hK₂ or
  obtain ⟨e''⟩ :=
    nonempty_integralHomology_equiv_of_areEquivalent D hframe hratio hmul hconst hjoin h J₂ f
  exact ⟨(e.trans e'.symm).trans e''⟩

include hframe hratio hmul hconst in
/-- **Invariance for one manifold from the moves and the sign ratios**: a chain of diagrams each
of whose steps matches the systems both ways, with generators of the structure joined. -/
theorem invariantOnOneManifold_of_signRatios {s : Manifold.VectorFieldClass (𝓡 3) Y} {f : Flavour}
    (hjoin : ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s,
      Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y))
    {D' : AnalyticDiagram o} {Step : AnalyticDiagram o → AnalyticDiagram o → Prop}
    (hstep : ∀ A B, Step A B → HaveMatchedHomologies A B f s ∧ HaveMatchedHomologies B A f s)
    (hchain : Relation.ReflTransGen Step D D') (hor : Nonempty D.Orientations)
    (hself : HaveMatchedHomologies D D f s) : InvariantOnOneManifold D D' f s :=
  invariantOnOneManifold_of_chain hstep hchain hor hself
    (fun hG => existsUnique_hasOrientationDifference D hframe hratio hmul hconst hG hjoin)
    fun _ _ h => holdsForGenericPath_equiv_of_areEquivalent D hframe hratio hmul hconst hjoin
      (let ⟨m, _, hm⟩ := hself
       ⟨m, AnalyticDiagram.holdsForGenericPath_mono hm fun _ hJ =>
         AnalyticDiagram.holdsForGenericPath_mono hJ fun _ h' => h'.2⟩) h

end FurtherProofs.DInvariant.HeegaardFloer

end
