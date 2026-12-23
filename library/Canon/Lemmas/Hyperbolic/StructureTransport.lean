/-
First consequences of a complete hyperbolic structure on a topological space.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Topology.ProperlyDiscontinuous
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Complete hyperbolic structures: transport and first consequences

* `Hyperbolic.CompleteStructure.transport`: a complete hyperbolic structure is carried along a
  homeomorphism, with the same group and the same volume.
* `Hyperbolic.CompleteStructure.iInf_volume_congr`: the infimum of the volumes of the complete
  hyperbolic structures is the same on homeomorphic spaces.
* `Hyperbolic.CompleteStructure.connectedSpace`: a space with a complete hyperbolic structure is
  connected.
* `Hyperbolic.CompleteStructure.proj_isQuotientCoveringMap`: the projection from hyperbolic space
  is a covering map with the group of the structure as its group of deck transformations.
* `Hyperbolic.CompleteStructure.isEmpty_of_compact_of_simplyConnected`: a compact simply connected
  space, such as the 3-sphere, has no complete hyperbolic structure.

This file imports the definition of `Hyperbolic.CompleteStructure`; it serves the modules above
that definition.
-/

open scoped ENNReal Topology
open Metric Set

namespace Hyperbolic

namespace CompleteStructure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A complete hyperbolic structure is carried along a homeomorphism: the group is the same and
the identification with the orbit space is composed with the homeomorphism. -/
noncomputable def transport (S : CompleteStructure X) (e : Y ≃ₜ X) : CompleteStructure Y where
  Γ := S.Γ
  free := S.free
  properlyDiscontinuous := S.properlyDiscontinuous
  homeomorph := e.trans S.homeomorph

/-- The group of the transported structure. -/
theorem transport_Γ (S : CompleteStructure X) (e : Y ≃ₜ X) : (S.transport e).Γ = S.Γ := rfl

/-- The volume of the transported structure. -/
theorem transport_volume (S : CompleteStructure X) (e : Y ≃ₜ X) :
    (S.transport e).volume = S.volume := rfl

/-- The infimum of the volumes of the complete hyperbolic structures is the same on homeomorphic
spaces. -/
theorem iInf_volume_congr (e : X ≃ₜ Y) :
    (⨅ S : CompleteStructure X, S.volume) = ⨅ S : CompleteStructure Y, S.volume := by
  refine le_antisymm (le_iInf fun S => ?_) (le_iInf fun S => ?_)
  · exact iInf_le_of_le (S.transport e) (le_of_eq (S.transport_volume e))
  · exact iInf_le_of_le (S.transport e.symm) (le_of_eq (S.transport_volume e.symm))

/-- A space with a complete hyperbolic structure is connected, as a quotient of hyperbolic
space. -/
theorem connectedSpace (S : CompleteStructure X) : ConnectedSpace X :=
  S.homeomorph.symm.surjective.connectedSpace S.homeomorph.symm.continuous

/-- The projection from hyperbolic space onto a space with a complete hyperbolic structure is a
covering map, the quotient by the group of the structure. -/
theorem proj_isQuotientCoveringMap (S : CompleteStructure X) :
    IsQuotientCoveringMap S.proj S.Γ := by
  have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩
  have hfin : ∀ (c : UpperHalfSpace) (r : ℝ),
      {g : S.Γ | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite :=
    fun c r => ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
      fun g hg => ⟨g.2, hg⟩
  have : ProperlyDiscontinuousSMul S.Γ UpperHalfSpace :=
    properlyDiscontinuousSMul_of_finite_closedBall hfin
  have : IsCancelSMul S.Γ UpperHalfSpace :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun g p h => Subtype.ext (S.free g g.2 p h)
  exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := S.Γ) (E := UpperHalfSpace)).homeomorph_comp S.homeomorph.symm

/-- A compact simply connected space has no complete hyperbolic structure: the projection from
hyperbolic space is a covering with the group of the structure as deck group, so that group is
trivial and hyperbolic space would be compact. -/
theorem isEmpty_of_compact_of_simplyConnected (Y : Type*) [TopologicalSpace Y]
    [CompactSpace Y] [SimplyConnectedSpace Y] : IsEmpty (CompleteStructure Y) := by
  refine ⟨fun S => ?_⟩
  have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩
  have e := S.proj_isQuotientCoveringMap.fundamentalGroupEquiv
    (x := S.proj (UpperHalfSpace.mk 0 1 one_pos)) ⟨_, rfl⟩
  have h2 : Subsingleton (S.Γ)ᵐᵒᵖ := e.symm.toEquiv.subsingleton
  have h3 : Subsingleton S.Γ := MulOpposite.opEquiv.subsingleton
  have : CompactSpace (MulAction.orbitRel.Quotient S.Γ UpperHalfSpace) :=
    S.homeomorph.compactSpace
  have hc : CompactSpace UpperHalfSpace :=
    compactSpace_of_finite_of_compactSpace_quotient (G := S.Γ)
  exact not_compactSpace_iff.2 inferInstance hc

end CompleteStructure

end Hyperbolic
