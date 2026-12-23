import Canon.Other.Proofs.Lemmas.Manifold.UnitSpeedCurve
import Canon.Published2.UnitSpeedCurve

/-!
# Unit-speed curves

The proofs ask that the derivative of a curve have norm one at the parameters in `J`, the official
notion that its derivative within `J` have norm one.  On an open set of parameters the two agree.
On any set `J` the notion of the proofs asks in addition that the curve be differentiable from both
sides at the points of `J`, and the official one that `J` have no isolated points; with these two
conditions added they agree again.

## Main results

* `Published2.Links.UnitSpeedCurve.isUnitCurve_iff`: the notions agree on open sets of parameters.
* `Published2.Links.UnitSpeedCurve.isUnitCurve_and_iff`: how they compare on all sets.
-/

open scoped ContDiff

namespace Published2.Links.UnitSpeedCurve

open Published2.UnitSpeedCurve (IsUnitSpeed)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E} {γ : ℝ → E}
  {J : Set ℝ}

/-- On every set of parameters without isolated points a unit-speed curve of the proofs is an
official one that is differentiable from both sides at the parameters, and conversely. -/
theorem isUnitCurve_and_iff : Canon.IsUnitCurve S γ J ∧ UniqueDiffOn ℝ J ↔
    IsUnitSpeed S J γ ∧ ∀ t ∈ J, DifferentiableAt ℝ γ t := by
  refine ⟨fun ⟨h, hJ⟩ ↦ ?_, fun ⟨h, hd⟩ ↦ ?_⟩
  · have hd : ∀ t ∈ J, DifferentiableAt ℝ γ t := fun t ht ↦ by
      by_contra h0
      simpa [deriv_zero_of_not_differentiableAt h0] using h.norm_deriv t ht
    exact ⟨⟨h.contDiffOn, h.mapsTo, fun t ht ↦
      (hd t ht).derivWithin (hJ t ht) ▸ h.norm_deriv t ht⟩, hd⟩
  · have hJ : UniqueDiffOn ℝ J := fun t ht ↦ by
      by_contra h0
      simpa [derivWithin_zero_of_not_uniqueDiffWithinAt h0] using h.norm_derivWithin t ht
    exact ⟨⟨h.contDiffOn, h.mapsTo, fun t ht ↦
      (hd t ht).derivWithin (hJ t ht) ▸ h.norm_derivWithin t ht⟩, hJ⟩

/-- **On an open set of parameters the unit-speed curves of the proofs are the official ones.** -/
theorem isUnitCurve_iff (hJ : IsOpen J) : Canon.IsUnitCurve S γ J ↔ IsUnitSpeed S J γ := by
  refine ⟨fun h ↦ (isUnitCurve_and_iff.1 ⟨h, hJ.uniqueDiffOn⟩).1, fun h ↦ ?_⟩
  exact (isUnitCurve_and_iff.2 ⟨h, fun t ht ↦
    (h.contDiffOn.contDiffAt (hJ.mem_nhds ht)).differentiableAt (by simp)⟩).1

end Published2.Links.UnitSpeedCurve
