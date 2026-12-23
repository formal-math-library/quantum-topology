import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.AxisPeriod
import Canon.Published3.Geometry.IsometryAxis

/-!
# Axes with a given translation length

The axes of an isometry are also recorded together with their translation length.

## Main results

* `Published3.Links.isAxis_iff`: a line is an axis if it is one with some translation length.
* `Published3.Links.isAxis_length_iff`: the translation length of an axis.
-/

namespace Published3.Links

variable {X : Type*} [PseudoMetricSpace X] {f : X ≃ᵢ X} {γ : ℝ → X} {ℓ : ℝ}

/-- A line is an axis of an isometry if the isometry translates along it by some length. -/
theorem isAxis_iff : IsAxis f γ ↔ ∃ ℓ, LowDimensionalTopology.Lerf.IsAxis f γ ℓ := by
  refine ⟨fun ⟨h, ℓ, hℓ, hf⟩ => ⟨ℓ, fun s t => ?_, hℓ, hf⟩,
    fun ⟨ℓ, h⟩ => ⟨?_, ℓ, h.pos, h.apply_eq⟩⟩
  · rw [h.dist_eq, Real.dist_eq]
  · exact Isometry.of_dist_eq fun s t => by rw [h.dist_eq, Real.dist_eq]

/-- The isometry translates along an axis by `ℓ` exactly if it moves the point at `0` to the point
at `ℓ > 0`. -/
theorem isAxis_length_iff (h : IsAxis f γ) :
    LowDimensionalTopology.Lerf.IsAxis f γ ℓ ↔ f (γ 0) = γ ℓ := by
  obtain ⟨ℓ', h'⟩ := isAxis_iff.1 h
  refine ⟨fun h => by rw [h.apply_eq, zero_add], fun hℓ => ?_⟩
  rw [h'.apply_eq, zero_add] at hℓ
  exact h.1.injective hℓ ▸ h'

end Published3.Links
