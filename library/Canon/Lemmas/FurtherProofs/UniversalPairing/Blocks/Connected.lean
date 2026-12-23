/-
Two manifolds with the same connectivity are cut into connected parts over the same surfaces.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Union
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.Connectivity

/-!
# Connected parts

When two `S`-manifolds have no component away from `S` and their components cut `S` in the same way,
both are cut into their components by functions with the same restriction to `S`.

## Main results

* `UniversalPairing.exists_connected_parts`: the functions.
* `UniversalPairing.connectedSpace_union`: a union of connected manifolds is connected.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m} {A B : SigmaManifold S}

/-- **Two manifolds without components away from `S` and with the same connectivity are cut into
connected parts** by functions with the same restriction to `S`. -/
theorem exists_connected_parts (hAB : connectivityOf A = connectivityOf B)
    (hA : ∀ x, ∃ p, A.boundaryMap p ∈ connectedComponent x)
    (hB : ∀ y, ∃ p, B.boundaryMap p ∈ connectedComponent y) :
    ∃ (a : LocallyConstant A.carrier (ConnectedComponents A.carrier))
      (b : LocallyConstant B.carrier (ConnectedComponents A.carrier))
      (s : LocallyConstant S.carrier (ConnectedComponents A.carrier)),
      (∀ p, a (A.boundaryMap p) = s p) ∧ (∀ p, b (B.boundaryMap p) = s p) ∧ Surjective s ∧
        (∀ k, IsConnected (a ⁻¹' {k})) ∧ ∀ k, IsConnected (b ⁻¹' {k}) := by
  have hiff : ∀ p q, ConnectedComponents.mk (A.boundaryMap p) =
      ConnectedComponents.mk (A.boundaryMap q) ↔ ConnectedComponents.mk (B.boundaryMap p) =
        ConnectedComponents.mk (B.boundaryMap q) := fun p q =>
    Setoid.ext_iff.1 (congrArg Prod.fst hAB) p q
  choose r hr using hB
  let a : LocallyConstant A.carrier (ConnectedComponents A.carrier) :=
    ⟨ConnectedComponents.mk, .of_constant_on_connected_components fun x y hy =>
      ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hy).symm⟩
  have hrB : ∀ y, ConnectedComponents.mk (B.boundaryMap (r y)) = ConnectedComponents.mk y :=
    fun y => ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq (hr y)).symm
  let b : LocallyConstant B.carrier (ConnectedComponents A.carrier) :=
    ⟨fun y => ConnectedComponents.mk (A.boundaryMap (r y)),
      .of_constant_on_connected_components fun x y hy => (hiff _ _).2 <| by
        rw [hrB, hrB]
        exact ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hy).symm⟩
  refine ⟨a, b, a.comap ⟨A.boundaryMap, A.contMDiff_boundaryMap.continuous⟩, fun p => rfl,
    fun p => (hiff _ _).2 (hrB _), fun k => ?_, fun k => ?_, fun k => ?_⟩ <;>
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
  · obtain ⟨p, hp⟩ := hA x
    exact ⟨p, ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hp).symm⟩
  · have h : a ⁻¹' {ConnectedComponents.mk x} = connectedComponent x :=
      connectedComponents_preimage_singleton
    rw [h]
    exact isConnected_connectedComponent
  · obtain ⟨p, hp⟩ := hA x
    have hpx : ConnectedComponents.mk (A.boundaryMap p) = ConnectedComponents.mk x :=
      ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hp).symm
    have h : b ⁻¹' {ConnectedComponents.mk x} = connectedComponent (B.boundaryMap p) := by
      rw [← connectedComponents_preimage_singleton, ← hpx]
      ext z
      refine (hiff (r z) p).trans ?_
      rw [hrB]
      exact Iff.rfl
    rw [h]
    exact isConnected_connectedComponent

/-- A union of connected manifolds along a surface which is not empty is connected. -/
theorem connectedSpace_union [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
    [hS : Nonempty S.carrier] {X : ClosedOrientedManifold (m + 1)} (h : A.IsUnion B X) :
    ConnectedSpace X.carrier := by
  obtain ⟨c, d, i, j, -, -, hi, hj, -, -, hcov, hmeet, -⟩ := h
  obtain ⟨p⟩ := hS
  refine connectedSpace_iff_univ.2 (hcov ▸ (isConnected_range hi.continuous).union
    ⟨i (A.boundaryMap p), mem_range_self _, ?_⟩ (isConnected_range hj.continuous))
  exact (hmeet _ _).2 ⟨p, rfl, rfl⟩ ▸ mem_range_self (B.boundaryMap p)

end UniversalPairing
