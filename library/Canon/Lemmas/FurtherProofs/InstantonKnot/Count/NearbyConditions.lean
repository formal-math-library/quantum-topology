/-
Conditions on solutions which depend on each other, and conditions which agree near a value.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Level

/-!
# Conditions near a value

## Main results

* `FurtherProofs.InstantonKnot.Theory.IsCondition.subst`: conditions whose parameter depends on
  another condition.
* `FurtherProofs.InstantonKnot.Problem.isLinearization_iff_of_eventually`: conditions which agree
  near a value have the same linearised problem there.
-/

open scoped Manifold ContDiff Topology
open Filter Manifold MeasureTheory Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {V D : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] {𝒯 : Theory T V D} [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {Λ Λ' Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- **Conditions whose parameter depends on another condition.** -/
theorem Theory.IsCondition.subst {C : Λ → (M → V) → Φ} (hC : 𝒯.IsCondition C)
    {c : Λ' → (M → V) → Λ} (hc : 𝒯.IsCondition c) : 𝒯.IsCondition fun l A => C (c l A) A where
  eq_of_isGaugeEquivalent l hA h := by
    rw [hc.eq_of_isGaugeEquivalent l hA h, hC.eq_of_isGaugeEquivalent _ hA h]
  exists_contDiff hA := by
    obtain ⟨f, hf, h⟩ := hC.exists_contDiff hA
    obtain ⟨g, hg, h'⟩ := hc.exists_contDiff hA
    exact ⟨fun y => f (g y, y.2), hf.comp (hg.prodMk contDiff_snd), fun l J w hJ => by
      rw [h' l J w hJ, h _ J w hJ]⟩
  exists_isCompact := by
    obtain ⟨K, hK, h⟩ := hC.exists_isCompact
    obtain ⟨K', hK', h'⟩ := hc.exists_isCompact
    refine ⟨K ∪ K', hK.union hK', fun l A hA ε hε => ?_⟩
    obtain ⟨δ, hδ, h1⟩ := h (c l A) A hA ε hε
    obtain ⟨δ', hδ', h2⟩ := h' l A hA δ hδ
    refine ⟨min δ δ', lt_min hδ hδ', fun l' A' hA' hl hx => h1 _ _ hA' ?_ fun x hx' =>
      (hx x (.inl hx')).trans_le (min_le_left _ _)⟩
    exact h2 l' A' hA' (hl.trans_le (min_le_right _ _)) fun x hx' =>
      (hx x (.inr hx')).trans_le (min_le_right _ _)

variable {P P' : Problem 𝒯 Λ Φ} {z : Λ × (M → V)}

/-- **Conditions which agree near a value** have the same linearised problem there. -/
theorem Problem.isLinearization_iff_of_eventually
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hm : P'.metric = P.metric)
    (ht : P'.term = P.term) (hz : 𝒯.IsField z.2) (hP : 𝒯.IsCondition P.condition)
    (hc : ∀ᶠ y in 𝓝 (P.condition z.1 z.2), ∀ l A, P.condition l A = y → P'.condition l A = y) :
    P'.IsLinearization z L ↔ P.IsLinearization z L := by
  refine forall_congr' fun l => forall_congr' fun J => forall_congr' fun w => forall_congr'
    fun hJ => and_congr ?_ (EventuallyEq.hasDerivAt_iff ?_)
  · simp only [Problem.sliceEquation, Problem.equation, hm, ht]
  · have h1 := hP.continuousAt_line hz l hJ
    rw [ContinuousAt, zero_smul, add_zero] at h1
    exact (h1.eventually hc).mono fun s hs => hs _ _ rfl

end FurtherProofs.InstantonKnot
