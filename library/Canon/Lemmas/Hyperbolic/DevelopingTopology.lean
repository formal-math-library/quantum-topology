/-
Neighbourhoods of a hyperbolic structure.
-/
import Canon.Hyperbolic.DeformationSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Neighbourhoods of a hyperbolic structure

* `Hyperbolic.DevelopingPair.mem_nhds_iff`: a structure is close to another when its developing map
  is uniformly close on a compact set.
-/

open Topology

namespace Hyperbolic.DevelopingPair

variable {X E Γ : Type*} [TopologicalSpace X] [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- **Neighbourhoods of a hyperbolic structure.**  A set of structures is a neighbourhood of `P₀` if
and only if it contains, for some compact set `K` in the universal covering and some `ε > 0`, every
structure whose developing map differs from that of `P₀` by less than `ε` on `K`. -/
theorem mem_nhds_iff {P₀ : DevelopingPair e} {s : Set (DevelopingPair e)} :
    s ∈ 𝓝 P₀ ↔ ∃ K : Set E, IsCompact K ∧ ∃ ε > 0, ∀ P : DevelopingPair e,
      (∀ x ∈ K, dist (P₀.dev x) (P.dev x) < ε) → P ∈ s := by
  rw [nhds_induced,
    ((nhds_basis_uniformity' ContinuousMap.hasBasis_compactConvergenceUniformity).comap _).mem_iff]
  constructor
  · rintro ⟨⟨K, V⟩, ⟨hK, hV⟩, hs⟩
    obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.1 hV
    exact ⟨K, hK, ε, hε, fun P hP => hs fun x hx => h (hP x hx)⟩
  · rintro ⟨K, hK, ε, hε, h⟩
    exact ⟨⟨K, _⟩, ⟨hK, Metric.dist_mem_uniformity hε⟩, fun P hP => h P hP⟩

end Hyperbolic.DevelopingPair
