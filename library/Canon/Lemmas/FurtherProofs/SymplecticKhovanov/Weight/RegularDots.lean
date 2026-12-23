/-
Regular values of the dots for generic structures.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.StructureCongr
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CornerDots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalSpace

/-!
# Regular values of dots

The structures of a suspension may change where something moves.  Almost every value of a condition
is regular at the discs that stay in the region of rest, for all these structures at once.  So it is
regular for a structure for which it is regular at the other discs.

## Main results

* `SeidelSmith.IsComparison.ae_isRegularValue`
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : ℝ → M → M} {L V : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : ℝ → M → ℤ}
  {A₀ : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}

/-- **Almost every value of a condition is regular** for all structures that agree with `A₀` in the
region of rest and for which it is regular at the discs that leave this region. -/
theorem IsComparison.ae_isRegularValue (hA₀ : IsComparison J F L V deg A₀) (hp : 2 < p)
    (hp' : p ≠ ⊤) (H : PointCondition (d + (1 + 1)) (M × PlanePair)) :
    ∀ᵐ c : ℂ, ∀ A, IsTamedPath (restingSet L) (movingSet F V) A →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ q : M × PlanePair, q.2 ∈ restRegion → A s q = A₀ s q) →
      (∀ x y u, IsDiscBetween (restingSet L) (movingSet F V) A x y u →
        (∃ z, (u z).2 ∉ restRegion) → stripForm u PointCondition.centre ∈ H.fibre c →
          H.IsRegularAt p (restingSet L) (movingSet F V) A x y u) →
      H.IsRegularValue p (restingSet L) (movingSet F V) A c := by
  obtain ⟨W, _, _, _, e, θ, kα, kβ, K, hconf⟩ := hA₀.exists_isConfinedPair
  have hemb := hconf.isClosedEmbedding.isEmbedding
  have : T2Space (M × PlanePair) := hemb.t2Space
  have : SecondCountableTopology (M × PlanePair) := hemb.secondCountableTopology
  filter_upwards [H.ae_isRegularValue hp hp' hconf.straight hconf.tamedPath hconf.finite_inter
    (hA₀.hasIndices.hasRegularDiscs hconf.tamedPath.complex.1 hconf.straight hconf.tamedPath hp
      hp')] with c hc A hA hAA₀ hleave x y u hu huc
  by_cases hrest : ∃ z, (u z).2 ∉ restRegion
  · exact hleave x y u hu hrest huc
  push Not at hrest
  have hu₀ : IsDiscBetween (restingSet L) (movingSet F V) A₀ x y u := by
    refine SymplecticKhovanov.isDiscBetween_of_notMem (U := (Prod.snd ⁻¹' restRegion)ᶜ)
      (fun s hs q hq => hAA₀ s hs q (of_not_not hq)) hu fun q hq h => h ?_
    rw [← StripPath.stripArc_eq_stripForm u q.2 ⟨q.1, hq.1⟩]
    exact hrest _
  refine (hc x y u hu₀ huc).congr hconf.straight hconf.tamedPath hA hp hp'
    (S := {q | q.2 ∈ restRegion}) (fun s hs q hq => (hAA₀ s hs q hq).symm) fun z => ?_
  have h1 := closure_mono (interior_mono fun ζ hζ => hζ.1) (mem_closure_interior_rest (hrest z))
  rw [← mem_preimage, isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd] at h1
  exact closure_mono (preimage_interior_subset_interior_preimage continuous_snd) h1

end SeidelSmith
