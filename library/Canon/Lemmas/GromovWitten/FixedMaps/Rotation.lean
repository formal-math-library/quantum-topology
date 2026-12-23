/-
The vector field by which a torus acts on the domain of a fixed map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FreeEnds

/-!
# Rotations of spheres in a surface

The domain of a fixed stable map has covers, which are spheres, and contracted curves.  A torus that
turns the target turns the covers and leaves the contracted curves fixed.

## Main results

* `GromovWitten.FixedMaps.exists_isRotation`: there is a vector field that does so.
* `GromovWitten.FixedMaps.IsRotation.unique`: there is only one.
-/

open Filter Function Set Topology RiemannSurface Canon.Models.RiemannSphereOnePoint OnePoint
open scoped Manifold

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {S : Set X}
  {ι : Type*} {j : ι → OnePoint ℂ → X}

/-- **The torus lifts to the curve**: some disjoint spheres in a surface can be turned with given
weights, while the other components stay fixed. -/
theorem exists_isRotation [Finite ι] (hj : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j k))
    (ho : ∀ k, IsOpenEmbedding (j k)) (hd : ∀ k l, k ≠ l → Disjoint (range (j k)) (range (j l)))
    (hS : ∀ k, j k ⁻¹' S ⊆ {((0 : ℂ) : OnePoint ℂ), ∞}) (u : ι → ℂ) :
    ∃ ξ, IsRotation S j u ξ := by
  obtain ⟨ξ, hξ, h1, h2⟩ := exists_tensorMap_eq hj ho hd (v := fun k => sphereField 0 (u k) 0)
    (S := S) (fun _ => sphereField_mem) fun k p hp => by
      rcases hS k hp with rfl | rfl
      · exact fieldValue_sphereField_zero ..
      · exact (fieldValue_sphereField_infty ..).trans neg_zero
  exact ⟨ξ, hξ, hj, ho, hd, hS, h1, h2⟩

/-- There is only one such field. -/
theorem IsRotation.unique {u : ι → ℂ} {ξ ξ' : atlas ℂ X → ℂ → ℂ} (h : IsRotation S j u ξ)
    (h' : IsRotation S j u ξ') : ξ = ξ' := by
  funext e z
  by_cases hz : ∃ k, e.1.symm z ∈ range (j k)
  · obtain ⟨k, hk⟩ := hz
    rw [← h.tensorMap_tensorMap h.mem.1 hk, ← h'.tensorMap_tensorMap h'.mem.1 hk, h.tensorMap_eq,
      h'.tensorMap_eq]
  · rw [h.eq_zero e z fun k hk => hz ⟨k, hk⟩, h'.eq_zero e z fun k hk => hz ⟨k, hk⟩]

end GromovWitten.FixedMaps
