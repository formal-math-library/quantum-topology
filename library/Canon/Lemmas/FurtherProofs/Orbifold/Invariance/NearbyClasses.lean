/-
Classes of solutions which persist stay near each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Persistence

/-!
# Classes which persist

The solutions of an equation depend on a parameter.  If their classes persist near one value of the
parameter, then for near values each solution is near one for this value, and the other way round.
Two solutions near one solution are equivalent.

## Main result

* `FurtherProofs.Orbifold.exists_pos_of_persists`
-/

open scoped Topology
open Filter
open FurtherProofs.InstantonKnot (Persists exists_finset_persists)

namespace FurtherProofs.Orbifold

/-- **Classes which persist** stay near each other and apart from the others. -/
theorem exists_pos_of_persists {G S W : Type*} [Group G] [MulAction G S] [PseudoEMetricSpace S]
    [IsIsometricSMul G S] [MetricSpace W] {π : S → W} {w₀ : W} (hπ : Continuous π)
    (hG : ∀ (g : G) y, π (g • y) = π y)
    (hcompact : ∀ y : ℕ → S, Tendsto (fun n => π (y n)) atTop (𝓝 w₀) →
      ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (h : ∀ z, π z = w₀ → Persists G π z) {p : S → Prop} (hp : ∀ (g : G) y, p (g • y) → p y)
    (hp' : ∀ z, π z = w₀ → ∀ᶠ y in 𝓝 z, p y) :
    ∃ ε > 0, (∀ z, π z = w₀ → ∀ y y', edist y z < ε → edist y' z < ε → π y = π y' →
        ∃ g : G, g • y = y') ∧
      ∀ δ > 0, ∀ᶠ w in 𝓝 w₀, (∀ y, π y = w → p y ∧ ∃ z, π z = w₀ ∧ edist y z < δ) ∧
        ∀ z, π z = w₀ → ∃ y, π y = w ∧ edist y z < δ := by
  obtain ⟨R, ⟨hR, hR'⟩, hN⟩ := exists_finset_persists hπ hG hcompact h
  choose! V hV hV' using fun z (hz : π z = w₀) => (h z hz).exists_smul_eq
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ r ∈ R, Metric.eball r ε ⊆ V r := by
    choose! e he he' using fun r (hr : r ∈ R) => EMetric.mem_nhds_iff.1 (hV r (hR r hr))
    exact ⟨R.inf e, (Finset.lt_inf_iff ENNReal.zero_lt_top).2 he, fun r hr =>
      (Metric.eball_subset_eball (Finset.inf_le hr)).trans (he' r hr)⟩
  refine ⟨ε, hε, fun z hz y y' hy hy' hyy => ?_, fun δ hδ => ?_⟩
  · obtain ⟨r, ⟨hr, g, rfl⟩, -⟩ := hR' z hz
    obtain ⟨k, hk⟩ := hV' _ (hR _ hr) (g • y) (hεV _ hr ((edist_smul_left g y z).trans_lt hy))
      (g • y') (hεV _ hr ((edist_smul_left g y' z).trans_lt hy')) (by rw [hG, hG, hyy])
    exact ⟨g⁻¹ * (k * g), by rw [mul_smul, mul_smul, hk, inv_smul_smul]⟩
  · filter_upwards [hN (fun r => Metric.eball r δ ∩ {y | p y}) fun r hr =>
      inter_mem (Metric.eball_mem_nhds r hδ) (hp' r (hR r hr))] with w ⟨f, hf, hf'⟩
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · obtain ⟨r, ⟨hr, g, hg⟩, -⟩ := hf' y hy
      refine ⟨hp g y (hg ▸ (hf r hr).1.2), g⁻¹ • r, (hG _ _).trans (hR r hr), ?_⟩
      rw [← edist_smul_left g, hg, smul_inv_smul]
      exact (hf r hr).1.1
    · obtain ⟨r, ⟨hr, g, hg⟩, -⟩ := hR' z hz
      refine ⟨g⁻¹ • f r, (hG _ _).trans (hf r hr).2, ?_⟩
      rw [← edist_smul_left g, smul_inv_smul, hg]
      exact (hf r hr).1.1

end FurtherProofs.Orbifold
