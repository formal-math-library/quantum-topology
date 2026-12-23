/-
Equicontinuous families converge along ultrafilters.
-/
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Convergence along ultrafilters

A bounded family of maps to a proper space which is equicontinuous at the points of a set, up to the
members outside of a set of an ultrafilter, converges along the ultrafilter, locally uniformly on
the set.

## Main results

* `FurtherProofs.PropertyP.exists_tendstoLocallyUniformlyOn`
-/

open Filter Topology Set Metric

namespace FurtherProofs.PropertyP

/-- **Equicontinuous families converge along ultrafilters.** -/
theorem exists_tendstoLocallyUniformlyOn {X V κ : Type*} [TopologicalSpace X]
    [PseudoMetricSpace V] [ProperSpace V] {l : Ultrafilter κ} {g : κ → X → V} {O : Set X} (a : V)
    {C : ℝ} (hb : ∀ x ∈ O, ∀ᶠ n in l, dist (g n x) a ≤ C)
    (hg : ∀ x ∈ O, ∀ ε > 0, ∃ U ∈ 𝓝[O] x, ∀ᶠ n in l, ∀ y ∈ U, dist (g n y) (g n x) ≤ ε) :
    ∃ g₀ : X → V, TendstoLocallyUniformlyOn g g₀ l O := by
  have : Nonempty V := ⟨a⟩
  have h0 : ∀ x ∈ O, ∃ b : V, Tendsto (fun n => g n x) l (𝓝 b) := fun x hx => by
    obtain ⟨b, -, hb⟩ := (isCompact_closedBall a C).ultrafilter_le_nhds
      (l.map fun n => g n x) (by
        rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
        exact hb x hx)
    exact ⟨b, hb⟩
  choose! g₀ hg₀ using h0
  refine ⟨g₀, Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x hx => ?_⟩
  obtain ⟨U, hU, h⟩ := hg x hx (ε / 4) (by positivity)
  refine ⟨U ∩ O, inter_mem hU self_mem_nhdsWithin, ?_⟩
  filter_upwards [h, (Metric.tendsto_nhds.1 (hg₀ x hx)) (ε / 4) (by positivity)] with n hn hnx y hy
  have h1 : dist (g₀ y) (g₀ x) ≤ ε / 4 := le_of_tendsto ((hg₀ y hy.2).dist (hg₀ x hx)) <| by
    filter_upwards [h] with m hm
    exact hm y hy.1
  have h2 := hn y hy.1
  rw [dist_comm] at hnx h2
  calc dist (g₀ y) (g n y) ≤ dist (g₀ y) (g₀ x) + dist (g₀ x) (g n x) + dist (g n x) (g n y) :=
        dist_triangle4 _ _ _ _
    _ < ε := by linarith

end FurtherProofs.PropertyP
