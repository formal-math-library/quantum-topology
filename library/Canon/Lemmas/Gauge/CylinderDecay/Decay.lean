/-
Exponential decay of flows of finite energy on a coordinate model.
-/
import Canon.Lemmas.Gauge.CylinderDecay.FourDim
import Canon.Lemmas.Gauge.CylinderDecay.Gap
import Canon.Lemmas.Gauge.CylinderDecay.HigherDecay
import Canon.Lemmas.Gauge.CylinderDecay.Slices
import Canon.Lemmas.Gauge.CylinderDecay.UniformGap

/-!
# Exponential decay of flows of finite energy

The curvature of a flow of finite energy tends to zero and its covariant derivatives on four-space
stay bounded.  A gap for the connections with small curvature then gives exponential decay of the
velocity on the slices, and with it exponential convergence in all derivatives to a flat
connection.

## Main results

* `Gauge.CylinderDecay.Model.IsFlow.exists_exponential_limit_of_gap`: exponential decay from a
  gap for the connections with small curvature.
* `Gauge.CylinderDecay.Model.IsFlow.exists_exponential_limit`: exponential decay when all flat
  structures are acyclic.
-/

open scoped ContDiff
open Filter Set

noncomputable section

namespace Gauge.CylinderDecay.Model.IsFlow

variable {ι : Type*} [Fintype ι] {Y : Model ι} {a : ℝ → ι → Fin 3 → Coord → Fib}

/-- **Exponential decay from a gap.**  If a gap holds for all connections with small curvature on
the closed outer boxes, a flow of finite energy converges exponentially in all derivatives to a flat
connection. -/
theorem exists_exponential_limit_of_gap (ha : Y.IsFlow a)
    (hgap : ∃ ε > 0, ∃ C : ℝ, ∀ b u, Y.IsConn b → Y.IsForm u →
      (∀ γ i, ∀ x ∈ Icc (Y.lo' γ) (Y.hi' γ), ‖Gauge.CylinderDecay.curv (b γ) i x‖ ≤ ε) →
      Y.energy u ≤ C * Y.defect b u) :
    ∃ δ > 0, ∃ b : ι → Fin 3 → Coord → Fib, Y.IsConn b ∧
      (∀ γ i, ∀ x ∈ Y.Q γ, Gauge.CylinderDecay.curv (b γ) i x = 0) ∧
      ∀ γ i (m : ℕ), ∀ K ⊆ Y.Q γ, IsCompact K → ∃ C : ℝ, ∀ t ≥ 1, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (fun p : ℝ × Coord => a p.1 γ i p.2 - b γ i p.2) (t, x)‖ ≤
          C * Real.exp (-δ * t) := by
  obtain ⟨ε, hε, C, hC⟩ := hgap
  have hsup : ∀ γ, ∀ K ⊆ Y.Q γ, IsCompact K → ∀ ε > 0, ∀ᶠ t in atTop, ∀ i, ∀ x ∈ K,
      ‖Gauge.CylinderDecay.curv (a t γ) i x‖ ≤ ε :=
    fun γ K hKQ hK ε hε => ha.eventually_norm_curv_le γ hK hKQ hε
  have hsmall : ∀ᶠ t in atTop, ∀ γ i, ∀ x ∈ Icc (Y.lo' γ) (Y.hi' γ),
      ‖Gauge.CylinderDecay.curv (a t γ) i x‖ ≤ ε :=
    eventually_all.2 fun γ => hsup γ _ (Y.outer_subset γ) isCompact_Icc ε hε
  obtain ⟨δ, hδ, hd⟩ := ha.exists_l2_decay_of_gap hsup ⟨C, by
    filter_upwards [hsmall, eventually_gt_atTop 0] with t ht ht0
    exact hC (a t) (velocity a t) (ha.isConn t ht0) (ha.isForm_velocity ht0) ht⟩
  exact ha.exists_limit_of_l2_decay hδ (fun γ K hKQ hK k => ha.exists_covNormSq_le γ hK hKQ k) hd

/-- **Exponential decay.**  If every flat structure on the bundle is acyclic, a flow of finite
energy converges exponentially in all derivatives to a flat connection. -/
theorem exists_exponential_limit (ha : Y.IsFlow a) (hY : Y.HasAcyclicFlat) :
    ∃ δ > 0, ∃ b : ι → Fin 3 → Coord → Fib, Y.IsConn b ∧
      (∀ γ i, ∀ x ∈ Y.Q γ, Gauge.CylinderDecay.curv (b γ) i x = 0) ∧
      ∀ γ i (m : ℕ), ∀ K ⊆ Y.Q γ, IsCompact K → ∃ C : ℝ, ∀ t ≥ 1, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (fun p : ℝ × Coord => a p.1 γ i p.2 - b γ i p.2) (t, x)‖ ≤
          C * Real.exp (-δ * t) :=
  ha.exists_exponential_limit_of_gap
    (Y.exists_uniform_gap hY fun _ hc hac => Y.exists_gap_of_isAcyclic hc hac)

end Gauge.CylinderDecay.Model.IsFlow

end
