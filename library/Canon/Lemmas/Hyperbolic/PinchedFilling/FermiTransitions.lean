/-
The changes of coordinates between the tube of a filled cusp and horospherical coordinates near the
core: Fermi coordinates followed by an isometry of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.FermiHorospherical
import Canon.Lemmas.Hyperbolic.PinchedFilling.MetricTransitions

/-!
# The Fermi changes of coordinates of a filled cusp

Near the core of a filled cusp the coordinates `(r, x, y)` of the tube are Fermi coordinates about
a geodesic of hyperbolic space, and the metric `dr² + F(r)² dx² + H(r)² dy²` of the tube, with
`F = c tubeF ρ` and `H = c tubeH ρ`, is `dr² + c² sinh² r dx² + c² cosh² r dy²` at distance less
than `ρ` from the core. The change from these coordinates to horospherical coordinates of
hyperbolic space is `Hyperbolic.fermiHoro c` followed by an isometry `γ` of hyperbolic space, read
in horospherical coordinates.

* `Hyperbolic.PinchedFilling.contDiff_fermiHoro_isometry`: this change of coordinates is smooth.
* `Hyperbolic.PinchedFilling.pullsBackNear_tube_fermiHoro`: it pulls the hyperbolic metric
  `dr² + e^{2r} (dx² + dy²)` back to the metric of the tube, at distance less than `ρ` from the
  core.
* `Hyperbolic.PinchedFilling.exists_pullsBackNear_fermiHoro_symm`: off the core it has smooth
  local inverses, which pull the metric of the tube back to the hyperbolic metric.
-/

open scoped Topology ContDiff
open Riemannian

noncomputable section

namespace Hyperbolic

namespace PinchedFilling

/-- Fermi coordinates followed by an isometry of hyperbolic space, read in horospherical
coordinates, form a smooth map. -/
theorem contDiff_fermiHoro_isometry (c : ℝ) (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ContDiff ℝ ∞
      fun z : E3 => UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm (fermiHoro c z))) :=
  (contDiff_horo_isometry γ).comp (contDiff_fermiHoro c)

/-- **From the tube to the core.** At distance less than `ρ` from the core, Fermi coordinates
followed by an isometry `γ` of hyperbolic space pull the hyperbolic metric
`dr² + e^{2r} (dx² + dy²)` of horospherical coordinates back to the metric
`dr² + (c tubeF ρ)² dx² + (c tubeH ρ)² dy²` of the tube. -/
theorem pullsBackNear_tube_fermiHoro {ρ c : ℝ} (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) {y : E3}
    (hy : y 0 < ρ) :
    PullsBackNear (warpedMetric (fun r => c * tubeF ρ r) fun r => c * tubeH ρ r)
      (warpedMetric Real.exp Real.exp)
      (fun z : E3 => UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm (fermiHoro c z)))) y := by
  have h1 : PullsBackNear (warpedMetric (fun r => c * Real.sinh r) fun r => c * Real.cosh r)
      (warpedMetric Real.exp Real.exp) (fermiHoro c) y :=
    PullsBackNear.of_forall (fun z u v => (warpedMetric_fermiHoro c z u v).symm) y
  have h2 := pullsBackNear_horo_isometry γ (fermiHoro c y)
  have h3 := h1.comp h2 ((contDiff_fermiHoro c).contDiffAt.of_le (by simp))
    ((contDiff_horo_isometry γ).contDiffAt.of_le (by simp))
  exact h3.congr_left (warpedMetric_tube_of_gt c hy)

/-- **From the core to the tube.** Off the core and at distance less than `ρ` from it, Fermi
coordinates followed by an isometry `γ` of hyperbolic space have a smooth local inverse `σ`,
and `σ` pulls the metric `dr² + (c tubeF ρ)² dx² + (c tubeH ρ)² dy²` of the tube back to the
hyperbolic metric `dr² + e^{2r} (dx² + dy²)` of horospherical coordinates. -/
theorem exists_pullsBackNear_fermiHoro_symm {ρ c : ℝ} (hc : c ≠ 0)
    (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) {y : E3} (hy0 : 0 < y 0) (hy : y 0 < ρ) :
    ∃ σ : E3 → E3,
      ContDiffAt ℝ ∞ σ (UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm (fermiHoro c y)))) ∧
      σ (UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm (fermiHoro c y)))) = y ∧
      (∀ᶠ z in 𝓝 (UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm (fermiHoro c y)))),
        UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm (fermiHoro c (σ z)))) = z) ∧
      (∀ᶠ z in 𝓝 y,
        σ (UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm (fermiHoro c z)))) = z) ∧
      PullsBackNear (warpedMetric Real.exp Real.exp)
        (warpedMetric (fun r => c * tubeF ρ r) fun r => c * tubeH ρ r) σ
        (UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm (fermiHoro c y)))) := by
  obtain ⟨σ₀, hσ₀, hσ₀y, hr, hl⟩ := exists_contDiffAt_leftInverse_fermiHoro hc hy0.ne'
  -- the isometry `γ` and its inverse in horospherical coordinates
  set ψ : E3 → E3 := fun z => UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm z)) with hψ
  set φ : E3 → E3 := fun z => UpperHalfSpace.horo (γ.symm (UpperHalfSpace.horo.symm z)) with hφ
  have hφψ : ∀ z, φ (ψ z) = z := fun z => by simp [hψ, hφ]
  have hψφ : ∀ z, ψ (φ z) = z := fun z => by simp [hψ, hφ]
  have hφc : ContDiff ℝ ∞ φ := contDiff_horo_isometry γ.symm
  have hT : ∀ z, UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm (fermiHoro c z))) =
      ψ (fermiHoro c z) := fun z => rfl
  have hφT : φ (ψ (fermiHoro c y)) = fermiHoro c y := hφψ _
  have hσ : ContDiffAt ℝ ∞ (σ₀ ∘ φ) (ψ (fermiHoro c y)) := by
    refine ContDiffAt.comp _ ?_ hφc.contDiffAt
    rw [hφT]
    exact hσ₀
  have hσy : (σ₀ ∘ φ) (ψ (fermiHoro c y)) = y := by
    rw [Function.comp_apply, hφT, hσ₀y]
  have hright : ∀ᶠ z in 𝓝 (ψ (fermiHoro c y)), ψ (fermiHoro c ((σ₀ ∘ φ) z)) = z := by
    have hcont : Filter.Tendsto φ (𝓝 (ψ (fermiHoro c y))) (𝓝 (fermiHoro c y)) := by
      have := hφc.continuous.continuousAt (x := ψ (fermiHoro c y))
      rwa [ContinuousAt, hφT] at this
    filter_upwards [hcont.eventually hr] with z hz
    rw [Function.comp_apply, hz, hψφ]
  have hleft : ∀ᶠ z in 𝓝 y, (σ₀ ∘ φ) (ψ (fermiHoro c z)) = z := by
    filter_upwards [hl] with z hz
    rw [Function.comp_apply, hφψ, hz]
  refine ⟨σ₀ ∘ φ, hσ, hσy, hright, hleft, ?_⟩
  have hpb : PullsBackNear (warpedMetric (fun r => c * tubeF ρ r) fun r => c * tubeH ρ r)
      (warpedMetric Real.exp Real.exp) (fun z : E3 => ψ (fermiHoro c z))
      ((σ₀ ∘ φ) (ψ (fermiHoro c y))) := by
    rw [hσy]
    exact pullsBackNear_tube_fermiHoro γ hy
  refine PullsBackNear.of_rightInverse hpb (Filter.Eventually.of_forall fun z => ?_)
    (hσ.of_le (by simp)) hright
  exact ((contDiff_fermiHoro_isometry c γ).differentiable (by simp)).differentiableAt

end PinchedFilling

end Hyperbolic
