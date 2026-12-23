import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Published3.Hyperbolic.CoveringStructure

/-!
# The hyperbolic structure of an orbit space of hyperbolic 3-space

A complete hyperbolic structure presents a space as the orbit space of hyperbolic 3-space by a
group of isometries. The hyperbolic structure that the proofs give to this space is the official one
of the base of an isometric covering by hyperbolic space.

## Main results

* `Published3.Links.OrbitSpaceStructure.manifoldStructure_eq`: the two structures are equal.
-/

open Filter Topology

namespace Published3.Links.OrbitSpaceStructure

open _root_.Hyperbolic

variable {X : Type*} [TopologicalSpace X]

/-- A group of isometries acts by isometries. -/
local instance isIsometricSMul (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    IsIsometricSMul Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩

/-- **The hyperbolic structure of an orbit space** is the official structure of the base of the
covering by hyperbolic 3-space. -/
theorem manifoldStructure_eq (S : CompleteStructure X) :
    S.manifoldStructure = Published3.Hyperbolic.coveringStructure
      ⟨upperHalfSpaceIsometryEquiv⟩ S.proj_isQuotientCoveringMap := by
  refine ManifoldStructure.eq_of_atlas_subset_atlas fun φ hφ p hp => ?_
  obtain ⟨ψ, hψ, hpψ, h⟩ := S.exists_mem_atlas_manifoldStructure p
  obtain ⟨g, hg⟩ := S.manifoldStructure.compatible ψ hψ φ hφ _ ⟨hpψ, hp⟩
  refine ⟨upperHalfSpaceIsometryEquiv.trans g, ?_⟩
  filter_upwards [h, S.proj_isQuotientCoveringMap.isCoveringMap.continuous.continuousAt.eventually
    hg] with q h₁ h₂
  rw [h₂, ← h₁]
  rfl

end Published3.Links.OrbitSpaceStructure
