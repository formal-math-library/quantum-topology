/-
The domains of 3-manifolds in the proofs are the official regular domains.
-/
import Canon.Lemmas.Links2.RegularDomain.FirstCoordinate
import Canon.Published2.RegularDomain.Basic
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Domain.Chart

/-!
# Regular domains of 3-manifolds

The proofs work with the closed subsets of a smooth 3-manifold that about each of their points are a
neighbourhood of it or a half-space in a chart.  These are the official regular domains: about an
interior point there is a chart with positive first coordinate.
-/

open scoped ContDiff Manifold

namespace Published2.Links.RegularDomain

/-- **The domains of the proofs are the regular domains**, in every smooth 3-manifold. -/
theorem isHalfSpaceDomain_iff {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] {D : Set X} :
    Canon.IsHalfSpaceDomain D ↔ Published2.IsRegularDomain 3 D := by
  refine and_congr_right fun _ => forall₂_congr fun x _ => ⟨?_, ?_⟩
  · rintro (h | ⟨φ, hφ, hx, h⟩)
    · obtain ⟨e, he, hx, hs, hpos⟩ := Manifold.exists_mem_maximalAtlas_apply_zero_pos (n := 3)
        isOpen_interior (mem_interior_iff_mem_nhds.2 h)
      exact ⟨e, hx, he, by simp, fun y hy => by
        simp [interior_subset (hs hy), (hpos y hy).le]⟩
    · exact ⟨φ, hx, hφ, by simp, fun q hq => by simpa using h q hq⟩
  · rintro ⟨e, hx, he⟩
    exact .inr ⟨e, he.mem_maximalAtlas, hx, fun q hq => by simpa using he.mem_iff q hq⟩

end Published2.Links.RegularDomain
