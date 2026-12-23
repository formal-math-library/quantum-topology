/-
Injective maps of manifolds that keep the boundary are open embeddings.
-/
import Canon.Lemmas.SkeinStructure.Guts.BoundaryDomain
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Injective maps that keep the boundary

By invariance of domain, a continuous injective map of manifolds of one dimension which sends
boundary points to boundary points is an open embedding.

## Main result

* `FurtherTheory.isOpenEmbedding_of_mapsTo_boundary`.
-/

open Set Topology TopManifold SkeinStructure.Guts

namespace FurtherTheory

/-- A continuous injective map of manifolds of one dimension which sends boundary points to boundary
points is an open embedding. -/
theorem isOpenEmbedding_of_mapsTo_boundary {n : ℕ} [NeZero n] {K N : Type*} [TopologicalSpace K]
    [TopologicalSpace N] (hK : IsTopologicalManifold n K) (hN : IsTopologicalManifold n N)
    {f : K → N} (hf : Continuous f) (hinj : Function.Injective f)
    (hbd : ∀ x ∈ boundary n K, f x ∈ boundary n N) : IsOpenEmbedding f := by
  refine isOpenEmbedding_of_mem_boundary_iff hK hN hf hinj fun x => ⟨fun h => ?_, hbd x⟩
  by_contra hx
  obtain ⟨φ, hφ⟩ := (hK.2.2 x).resolve_right fun ⟨_, Φ, h, h0⟩ => hx ⟨Φ, h, h0⟩
  obtain ⟨ψ, hψ⟩ := (isOpen_image_and_exists_chart_of_injOn hN φ.open_target
    (hf.comp_continuousOn φ.continuousOn_symm)
    fun a ha b hb e => φ.symm.injOn ha hb (hinj e)).2 (f x)
      ⟨φ x, φ.map_source hφ, congrArg f (φ.left_inv hφ)⟩
  exact notMem_boundary_of_mem_source ψ hψ h

end FurtherTheory
