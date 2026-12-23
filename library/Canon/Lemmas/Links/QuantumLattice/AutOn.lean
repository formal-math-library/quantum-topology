/-
Automorphisms of the algebra of a region, extended by the identity.
-/
import Canon.Lemmas.Quantum.Lattice.TwoDim.RegionAut
import Canon.Quantum.Lattice.PlanarPath

/-!
# Automorphisms of regions

The automorphisms of the algebra of a region, extended by the identity, are the automorphisms of the
quasi-local algebra that are supported in the region. So they form a group, increasing with the
region, and those of disjoint regions commute.

## Main results

* `Published.QuantumLattice.isAutOn_iff_mem_supportedAut`
-/

namespace Published.QuantumLattice

open Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι} {Γ : Set V}
  {η : A ≃⋆ₐ[ℂ] A}

/-- The automorphisms of the algebra of a region are the automorphisms supported in the region. -/
theorem isAutOn_iff_mem_supportedAut : hι.IsAutOn Γ η ↔ η ∈ hι.supportedAut Γ := by
  refine ⟨fun h => ⟨h.2, fun a ha => ⟨h.1.subset ⟨a, ha, rfl⟩, ?_⟩⟩,
    fun h => ⟨Set.Subset.antisymm (Set.image_subset_iff.2 fun a ha => (h.2 a ha).1)
      fun a ha => ⟨η.symm a, (h.2 a ha).2, η.apply_symm_apply a⟩, h.1⟩⟩
  obtain ⟨b, hb, rfl⟩ := h.1.symm.subset ha
  rwa [StarAlgEquiv.symm_apply_apply]

variable (hι Γ) in
/-- The identity is an automorphism of every region. -/
theorem isAutOn_one : hι.IsAutOn Γ 1 :=
  isAutOn_iff_mem_supportedAut.2 (one_mem _)

end Published.QuantumLattice
