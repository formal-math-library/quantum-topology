/-
Closed surfaces in the solid cylinder as subsets of space.
-/
import Canon.BarNatan.EmbeddedCob3

/-!
# Closed surfaces in the solid cylinder

A cobordism between empty curves, embedded in the solid cylinder over the disc, is a closed surface
in the inside of the cylinder.

## Main results

* `Supplements.exists_equation_of_isCobordism`: near each point it has a regular equation.
* `Supplements.exists_levels_of_isVertical`: it keeps away from the two ends.
-/

open Set BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
open scoped ContDiff Topology

namespace Supplements

variable {C : Set (ℂ × ℝ)}

/-- Near each of its points a closed surface in the solid cylinder has a regular equation. -/
theorem exists_equation_of_isCobordism (hC : IsCobordism ∅ ∅ ∅ C) {p : ℂ × ℝ} (hp : p ∈ C) :
    ∃ g : ℂ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ᶠ q in 𝓝 p, q ∈ C ↔ g q = 0) ∧ ∃ v, fderiv ℝ g p v ≠ 0 := by
  obtain ⟨-, -, -, hs, hn, h0, h1, hw⟩ := hC
  obtain ⟨U, g, hU, hpU, hg, hv, hCU⟩ := hn p hp
  obtain ⟨h2, h3, h4⟩ := hs hp
  have hi : p ∈ Metric.ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    refine ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 h2).lt_of_ne fun h => ?_),
      h3.lt_of_ne fun h => ?_, h4.lt_of_ne fun h => ?_⟩
    · exact ((hw p.1 p.2 h).1 hp).1
    · exact (h0 p.1).1 (h ▸ hp)
    · exact (h1 p.1).1 (h ▸ hp)
  refine ⟨g, hg, ?_, (hv p hpU).imp fun v h => h.2⟩
  filter_upwards [hU.mem_nhds hpU, (Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds hi] with q hq hq'
  have h5 := Set.ext_iff.1 hCU q
  refine ⟨fun h => (h5.1 ⟨h, hq⟩).2.2, fun h => (h5.2 ⟨hq, ?_, h⟩).1⟩
  exact ⟨Metric.ball_subset_closedBall hq'.1, hq'.2.1.le, hq'.2.2.le⟩

/-- A closed surface in the solid cylinder keeps away from the two ends if it is vertical near them.
-/
theorem exists_levels_of_isVertical (hC : IsCobordism ∅ ∅ ∅ C) (hCv : IsVertical C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ C, ε ≤ p.2 ∧ p.2 ≤ 1 - ε := by
  obtain ⟨-, -, -, hs, -, h0, h1, -⟩ := hC
  obtain ⟨ε, hε, h⟩ := hCv
  refine ⟨ε, hε, fun p hp => ⟨?_, ?_⟩⟩ <;> by_contra! h'
  · exact (h0 p.1).1 (((h p.1 p.2).1 (hs hp).2.1 h').1 hp)
  · exact (h1 p.1).1 (((h p.1 p.2).2 h' (hs hp).2.2).1 hp)

end Supplements
