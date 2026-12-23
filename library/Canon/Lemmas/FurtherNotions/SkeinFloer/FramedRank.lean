/-
The ranks of the framed Floer cohomology, from framed Lagrangians.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.HypercohomologyTransport
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.FramedPair
import Canon.Lemmas.FurtherNotions.PerverseDescent.PerverseSheaf
import Canon.Lemmas.FurtherNotions.SkeinFloer.FramedSheaf

/-!
# Ranks of the framed Floer cohomology

The framed sheaf-theoretic Floer cohomology of a three-manifold is the hypercohomology of the
perverse sheaf of framed Lagrangians of a Heegaard splitting.  Every splitting has such Lagrangians,
and these have one perverse sheaf.

## Main results

* `FarTopology.SkeinFloer.hasFramedFloerRank_iff`
-/

open FurtherTheory.LagrangianFloer (FramedLagrangians)

noncomputable section

namespace FarTopology.SkeinFloer

universe u

/-- **The framed Floer cohomology is the hypercohomology of the perverse sheaf of framed
Lagrangians.**  The rank of `HP_#^i(Y)` is `N` if and only if `Y` has a Heegaard splitting and, for
all framed Lagrangians of all its splittings, the `i`-th hypercohomology of their perverse sheaf has
rank `N`. -/
theorem hasFramedFloerRank_iff (k : Type) [CommRing k] [IsDomain k] (Y : Type u)
    [TopologicalSpace Y] [T2Space Y] (i : ℤ) (N : ℕ) :
    HasFramedFloerRank k Y i N ↔
      (∃ (g : ℕ) (U₀ U₁ : Set Y), Manifold3.IsHeegaardSplitting g U₀ U₁) ∧
      ∀ (g : ℕ) (U₀ U₁ : Set Y) (h : Manifold3.IsHeegaardSplitting g U₀ U₁)
        (L : FramedLagrangians h),
        ∃ K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k)),
          FurtherTheory.LagrangianFloer.IsPerverseSheafOfPair k L.isIntersection K ∧
            Module.rank k ((ClassicalLanglands.hypercohomology k L.intersection i).obj K) =
              (N : Cardinal) := by
  constructor
  · rintro ⟨⟨g, U₀, U₁, h, -⟩, H⟩
    refine ⟨⟨g, U₀, U₁, h⟩, fun g U₀ U₁ h L => ?_⟩
    obtain ⟨K, hK⟩ := FurtherNotions.PerverseDescent.exists_isPerverseSheafOfPair k L.isIntersection
    exact ⟨K, hK, H g U₀ U₁ h (.ofFramedLagrangians L) K
      ((SurfaceGenerators.isFramedSheaf_ofFramedLagrangians_iff L k K).2 hK)⟩
  · rintro ⟨⟨g, U₀, U₁, h⟩, H⟩
    refine ⟨?_, fun g U₀ U₁ h T K hK => ?_⟩
    · obtain ⟨μ⟩ := nonempty_splittingMarking h
      obtain ⟨K, hK, -⟩ := H g U₀ U₁ h (.ofGenerators h μ.base μ.surfaceGroup)
      exact ⟨g, U₀, U₁, h, .ofMarking h μ, K,
        ((SurfaceGenerators.ofMarking h μ).isFramedSheaf_iff k K).2 hK⟩
    · obtain ⟨P, hP, hN⟩ := H g U₀ U₁ h (.ofGenerators h T.basePoint T.generators)
      obtain ⟨e⟩ := nonempty_hypercohomologyIso_of_derivedIso
        (FurtherNotions.PerverseDescent.nonempty_iso ((T.isFramedSheaf_iff k K).1 hK) hP) i
      exact e.toLinearEquiv.rank_eq.trans hN

end FarTopology.SkeinFloer

end
