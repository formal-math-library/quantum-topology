import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ZeroLocusPresentation
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ZeroLocusTransfer

/-!
# Local systems as a zero locus from a chart presentation

When local systems are the zero locus of the polar part and the stacks over the bundles met by a
family are smooth Artin stacks with a smooth separated forgetful map, local systems are presented
as a zero locus.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Sections 10 and 11.1.

## Main results

* `LanglandsSpectral.PoleChart.isZeroLocusStack_localSystems_of_openPresentation`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry
open Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open DerivedGeometry.Prestack

namespace LanglandsSpectral.PoleChart

/-- **Local systems with such a presentation are a zero locus.** -/
theorem isZeroLocusStack_localSystems_of_openPresentation {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X} {Z : Prestack k} {ι : Type (u + 1)}
    {u : ι → (P.bundleStack Z).points _⦋0⦌} (h : P.MeetsLocalSystems Z u)
    (hG : InfinityCat.IsEquivalence (P.toZeroLocus Z).left)
    (hstacks : ∀ W : Prestack k, W = P.openBundles Z u ∨ W = P.openPole Z u ∨ W = P.openPolar Z u →
      IsArtinStack W ∧ IsLocallyAlmostOfFiniteType W ∧
        ∃ v : PUnit.{u + 2} → W.points _⦋0⦌, IsSmoothAtlas W v)
    (hX : IsSmoothStack (P.openBundles Z u)) (hU : IsSmoothStack (P.openPole Z u))
    (hf : IsSmoothSchematic (P.openForget Z u)) (hfsep : IsSeparatedMap (P.openForget Z u)) :
    IsZeroLocusStack (localSystems X Z) :=
  IsZeroLocusStack.of_isEquivalence hstacks hX hU (P.openForget Z u) hf hfsep (P.openZero Z u)
    (by
      rw [P.openZero_openForget Z u]
      have := animatedAlgebras.quasicategory k
      have : SSet.InnerFibration (P.openBundles Z u).proj :=
        (P.openBundles Z u).property.innerFibration
      exact areNaturallyEquivalentOver_of_transformation (fst _ Δ[1] ≫ 𝟙 _)
        (by rw [SSet.ι₀_fst_assoc]; rfl)
        (by rw [SSet.ι₁_fst_assoc]) (Category.assoc _ _ _) fun k =>
          isInvertibleEdge_of_edge_eq (f := SSet.Edge.id
            ((𝟙 (P.openBundles Z u).points : _ ⟶ _).app _ k))
            (component_fst_comp (𝟙 (P.openBundles Z u).points) k).symm
            (isInvertibleEdge_id _))
    (P.openPolarPart Z u) (openToZeroLocus h) (isEquivalence_openToZeroLocus h hG)

end LanglandsSpectral.PoleChart

end
