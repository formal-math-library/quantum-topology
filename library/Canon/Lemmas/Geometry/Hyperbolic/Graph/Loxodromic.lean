/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Combinatorics.SimpleGraph.Hyperbolic
import Canon.Lemmas.Geometry.Hyperbolic.Graph.TranslationLength

/-!
# Loxodromic automorphisms and translation lengths

The translation length of an automorphism `e` of a connected graph is the limit of the distances
from `v` to `eⁿ v`, divided by `n`.  It exists for every vertex `v`, and `e` is loxodromic exactly
when it is positive.

## Main results

* `SimpleGraph.isLoxodromic_iff_translationLength_pos`
-/

open Filter Topology

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Loxodromic automorphisms** of a connected graph are those with positive translation length,
the limit of the distances from `v` to `eⁿ v` divided by `n`, for any vertex `v`. -/
theorem isLoxodromic_iff_translationLength_pos (hG : G.Connected) (e : G ≃g G) (v : V) :
    IsLoxodromic e ↔ ∃ τ : ℝ, 0 < τ ∧
      Tendsto (fun n : ℕ => (G.dist v ((e ^ n) v) : ℝ) / n) atTop (𝓝 τ) := by
  obtain ⟨τ, hτ, -, h⟩ := exists_translationLength e hG
  refine ⟨fun he => ⟨τ, ?_, hτ v⟩, fun ⟨σ, hσ, h'⟩ => ⟨hG, h ?_⟩⟩
  · obtain ⟨L, C, hL, -, hb⟩ := he.2 v
    have hlim : Tendsto (fun n : ℕ => 1 / L - C / n) atTop (𝓝 (1 / L)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat C)
    refine (show 0 < 1 / L by positivity).trans_le (le_of_tendsto_of_tendsto hlim (hτ v) ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := (hb 0 n).1
    rw [Int.cast_zero, zero_sub, abs_neg, Int.cast_natCast, abs_of_pos hn', zpow_zero,
      zpow_natCast] at this
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne', div_mul_eq_mul_div, one_mul]
    exact this
  · exact tendsto_nhds_unique h' (hτ v) ▸ hσ

end SimpleGraph
