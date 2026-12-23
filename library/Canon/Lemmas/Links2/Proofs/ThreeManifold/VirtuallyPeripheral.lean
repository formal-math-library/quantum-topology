/-
Subgroups that are virtually peripheral.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.Peripheral
import Canon.FundamentalGroup.Peripheral

/-!
# Virtually peripheral subgroups

A subgroup of the fundamental group of a 3-manifold is peripheral in the sense of the proof on tower
maps when it is contained, up to powers of its elements, in a peripheral subgroup.

## Main result

* `Published2.Links.ThreeManifold.isPeripheral_iff`.
-/

open LowDimensionalTopology.Tower
open FundamentalGroup (peripheralStructureB peripheralSubgroupB fundamentalGroupMulEquivOfPath)

namespace Published2.Links.ThreeManifold

variable {X : Type} [TopologicalSpace X]

/-- **Virtually peripheral subgroups.**  For a 3-manifold with boundary, a subgroup `K` of the
fundamental group is peripheral in the sense of the proof on tower maps exactly when one of the
subgroups in the official peripheral structure contains, for every element of `K`, a power of it
with exponent at least one. -/
theorem isPeripheral_iff (hX : TopManifold.IsTopologicalManifold 3 X) {x₀ : X}
    {K : Subgroup (FundamentalGroup X x₀)} :
    IsPeripheral x₀ K ↔ ∃ S ∈ peripheralStructureB 3 X x₀, ∃ P ∈ S, ∀ g ∈ K, ∃ k : ℕ,
      k ≠ 0 ∧ g ^ k ∈ P := by
  have hb : TopManifold.boundary 3 X = Canon.manifoldBoundary 3 X := hX.boundary_eq_other
  rw [peripheralStructureB, hb]
  have key : ∀ (a : Canon.manifoldBoundary 3 X) (w : Path x₀ (a : X)) (g : FundamentalGroup X x₀),
      fundamentalGroupMulEquivOfPath w g ∈
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Canon.manifoldBoundary 3 X, X)) a).range ↔
      g ∈ peripheralSubgroupB (Canon.manifoldBoundary 3 X) a w.symm := fun a w g => by
    refine ⟨fun h => ⟨_, h, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply w g⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    have h := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply w.symm x
    rw [Path.symm_symm] at h
    change fundamentalGroupMulEquivOfPath w (fundamentalGroupMulEquivOfPath w.symm x) ∈ _
    rw [h]
    exact hx
  constructor
  · rintro ⟨a, w, h⟩
    refine ⟨_, ⟨a, w.symm, rfl⟩, _, ⟨1, rfl⟩, fun g hg => ?_⟩
    obtain ⟨k, hk, hgk⟩ := h g hg
    rw [← map_pow, key] at hgk
    refine ⟨k, hk, _, hgk, ?_⟩
    change MulAut.conj (1 : FundamentalGroup X x₀) (g ^ k) = g ^ k
    rw [map_one]
    rfl
  · rintro ⟨_, ⟨a, γ, rfl⟩, _, ⟨c, rfl⟩, h⟩
    have hP : IsPeripheral x₀ (peripheralSubgroupB (Canon.manifoldBoundary 3 X) a γ) :=
      ⟨a, γ.symm, fun g hg => ⟨1, one_ne_zero, by
        rw [pow_one, key, Path.symm_symm]
        exact hg⟩⟩
    exact (hP.map_conj c).of_pow_mem h

end Published2.Links.ThreeManifold
