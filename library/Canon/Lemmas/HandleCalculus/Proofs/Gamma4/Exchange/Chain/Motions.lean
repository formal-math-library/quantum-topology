/-
The vertical motions carrying a capped ball through the exchange.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Chain.Slab

/-!
# Motions through the exchange

Two paths of vertical diffeomorphisms resting outside the slab. The first carries a column over a
set down by three units and one over the box of the second saddle up by three. The second then
raises the part of the first column just below the middle back to the top of the slab, resting
near what lies lower in it and over the box.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.exists_motions`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4.SaddlePair

variable (X : SaddlePair)

/-- The two motions, for a set off the box of the second saddle. -/
theorem exists_motions {K : Set ℂ} (hK : IsCompact K)
    (hd : Disjoint K (X.chart 1 '' closedBall 0 1)) {σ : ℝ} (hσ : σ ∈ Ioc 0 (1 / 20)) :
    ∃ M G : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ),
      (IsDiffeoPath M ∧ (∀ p, M 0 p = p) ∧ (∀ t, IsVertical (M t)) ∧
        ∀ t p, 3 - σ / 8 ≤ |X.relHeight p| → M t p = p) ∧
      (IsDiffeoPath G ∧ (∀ p, G 0 p = p) ∧ (∀ t, IsVertical (G t)) ∧
        ∀ t p, 3 - σ / 8 ≤ |X.relHeight p| → G t p = p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ X.piece K (3 / 5) (3 - σ / 2),
        ∀ᶠ p in 𝓝 q, M t p = p + (0, X.unit * (t * -3))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ X.piece (X.chart 1 '' closedBall 0 1) (-2) (-1),
        ∀ᶠ p in 𝓝 q, M t p = p + (0, X.unit * (t * 3))) ∧
      (∀ t q, X.relHeight q < -2 / 5 ∨ q.1 ∈ X.chart 1 '' closedBall 0 1 →
        ∀ᶠ p in 𝓝 q, G t p = p) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ X.piece K (-2 * σ) (-σ),
        ∀ᶠ p in 𝓝 q, G t p = p + (0, X.unit * (t * 3)) := by
  obtain ⟨hσ0, hσ1⟩ := hσ
  have hb : IsCompact (X.chart 1 '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image (X.chart 1).continuous
  obtain ⟨U, U', hU, hU', hKU, hbU, hUU'⟩ := SeparatedNhds.of_isCompact_isCompact hK hb hd
  obtain ⟨T, hT, hT0, hTv, hTf, hTs⟩ := X.exists_shift hK hU hKU (l := -29 / 10) (a := -5 / 2)
    (b := 3 - σ / 4) (u := 3 - σ / 8) (by norm_num) (by linarith) (-3)
  obtain ⟨S, hS, hS0, hSv, hSf, hSs⟩ := X.exists_shift hb hU' hbU (l := -14 / 5) (a := -5 / 2)
    (b := 5 / 2) (u := 14 / 5) (by norm_num) (by norm_num) 3
  obtain ⟨G, hG, hG0, hGv, hGf, hGs⟩ := X.exists_shift hK hU hKU (l := -2 / 5) (a := -1 / 5)
    (b := 3 - σ / 4) (u := 3 - σ / 8) (by norm_num) (by linarith) 3
  have houter : ∀ {l u : ℝ}, -(3 - σ / 8) ≤ l → u ≤ 3 - σ / 8 → ∀ p : ℂ × ℝ,
      3 - σ / 8 ≤ |X.relHeight p| → X.relHeight p ∉ Ioo l u := fun hl hu p hp h => by
    rcases le_abs'.1 hp with h' | h' <;> linarith [h.1, h.2]
  refine ⟨fun t => (T t).trans (S t), G, ⟨hT.trans hS, fun p => ?_, fun t => (hTv t).trans (hSv t),
    fun t p hp => ?_⟩, ⟨hG, hG0, hGv, fun t p hp => ?_⟩, fun t ht q hq => ?_, fun t ht q hq => ?_,
    fun t q hq => ?_, fun t ht q hq => ?_⟩
  · show S 0 (T 0 p) = p
    rw [hT0, hS0]
  · show S t (T t p) = p
    rw [hTf t p (.inr (houter (by linarith) le_rfl p hp)),
      hSf t p (.inr (houter (by linarith) (by linarith) p hp))]
  · exact hGf t p (.inr (houter (by linarith) le_rfl p hp))
  · filter_upwards [hTs t ht q hq.1 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      ⟨by linarith [hq.2.1, ht.2], by linarith [hq.2.2, ht.1]⟩,
      (hU.preimage continuous_fst).mem_nhds (hKU hq.1)] with p hp hpU
    show S t (T t p) = _
    rw [hp]
    exact hSf t _ (.inl fun h => disjoint_left.1 hUU' hpU (by simpa using h))
  · filter_upwards [hSs t ht q hq.1 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      ⟨by linarith [hq.2.1, ht.1], by linarith [hq.2.2, ht.2]⟩,
      (hU'.preimage continuous_fst).mem_nhds (hbU hq.1)] with p hp hpU
    show S t (T t p) = _
    rw [hTf t p (.inl fun h => disjoint_left.1 hUU' h hpU), hp]
  · rcases hq with h | h
    · filter_upwards [X.contDiff_relHeight.continuous.continuousAt.eventually_lt continuousAt_const
        h] with p hp
      exact hGf t p (.inr fun h' => (lt_trans h'.1 hp).false)
    · filter_upwards [(hU'.preimage continuous_fst).mem_nhds (hbU h)] with p hp
      exact hGf t p (.inl fun h' => disjoint_left.1 hUU' h' hp)
  · exact hGs t ht q hq.1 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      ⟨by linarith [hq.2.1, ht.1], by linarith [hq.2.2, ht.2]⟩

end HandleCalculus.Gamma4.SaddlePair

end
