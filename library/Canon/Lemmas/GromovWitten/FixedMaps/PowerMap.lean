/-
The power maps of the Riemann sphere.
-/
import Canon.Lemmas.ComplementaryLemmas.Plumbing.Sphere

/-!
# Power maps of the sphere

## Main results

* `GromovWitten.FixedMaps.mdifferentiable_map_pow`: the map `z ↦ z ^ d` of the sphere is
  holomorphic.
-/

open Filter Set Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten.FixedMaps

/-- The cover `z ↦ z ^ d` of the sphere is holomorphic. -/
theorem mdifferentiable_map_pow {d : ℕ} (hd : d ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (OnePoint.map fun z : ℂ => z ^ d) := by
  refine ComplementaryLemmas.Plumbing.mdifferentiable_of_finite ?_ finite_empty
    (g := fun z => z ^ d) fun z _ => ⟨differentiableAt_pow d, rfl⟩
  refine OnePoint.continuous_map (continuous_pow d) ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_pow]
  exact (tendsto_pow_atTop hd).comp tendsto_norm_cobounded_atTop

end GromovWitten.FixedMaps
