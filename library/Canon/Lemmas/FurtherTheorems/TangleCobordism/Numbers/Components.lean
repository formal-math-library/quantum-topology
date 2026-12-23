/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The components of a finite union of connected sets

The components of a space that is covered by finitely many connected closed sets are the classes of
these sets for the equivalence relation that any two sets with a common point generate.

## Main results

* `FurtherTheorems.TangleCobordism.nonempty_equiv_connectedComponents`
* `FurtherTheorems.TangleCobordism.nonempty_equiv_connectedComponents_of_eq_iUnion`
-/

open Set Topology

namespace FurtherTheorems.TangleCobordism

variable {X J : Type*} [TopologicalSpace X] [Finite J]

/-- The components of a space that is covered by finitely many connected closed pieces. -/
theorem nonempty_equiv_connectedComponents {A : J → Set X} (hc : ∀ j, IsConnected (A j))
    (hA : ∀ j, IsClosed (A j)) (hU : ⋃ j, A j = univ) :
    Nonempty ((Quot fun i j => (A i ∩ A j).Nonempty) ≃ ConnectedComponents X) := by
  choose p hp using fun j => (hc j).nonempty
  have hmk : ∀ {j x}, x ∈ A j → ConnectedComponents.mk x = ConnectedComponents.mk (p j) :=
    fun {j x} hx => ConnectedComponents.coe_eq_coe'.2
      ((hc j).isPreconnected.subset_connectedComponent (hp j) hx)
  let f : Quot (fun i j => (A i ∩ A j).Nonempty) → ConnectedComponents X :=
    Quot.lift (fun j => ConnectedComponents.mk (p j)) fun i j ⟨x, hi, hj⟩ =>
      (hmk hi).symm.trans (hmk hj)
  refine ⟨Equiv.ofBijective f ⟨?_, fun c => ?_⟩⟩
  · rintro ⟨i⟩ ⟨j⟩ hij
    set r : J → J → Prop := fun i j => (A i ∩ A j).Nonempty
    let U : Set X := ⋃ i' : {i' : J // Quot.mk r i' = Quot.mk r i}, A i'
    let V : Set X := ⋃ i' : {i' : J // Quot.mk r i' ≠ Quot.mk r i}, A i'
    have hV : Uᶜ = V := by
      ext x
      constructor
      · intro hx
        obtain ⟨j', hj'⟩ := mem_iUnion.1 (hU.symm ▸ mem_univ x)
        exact mem_iUnion.2 ⟨⟨j', fun h => hx (mem_iUnion.2 ⟨⟨j', h⟩, hj'⟩)⟩, hj'⟩
      · rintro hx hx'
        obtain ⟨⟨a, ha⟩, hxa⟩ := mem_iUnion.1 hx
        obtain ⟨⟨b, hb⟩, hxb⟩ := mem_iUnion.1 hx'
        exact ha ((Quot.sound (r := r) ⟨x, hxa, hxb⟩).trans hb)
    have hclopen : IsClopen U := ⟨isClosed_iUnion_of_finite fun _ => hA _, by
      rw [← isClosed_compl_iff, hV]
      exact isClosed_iUnion_of_finite fun _ => hA _⟩
    have h1 : p i ∈ U := mem_iUnion.2 ⟨⟨i, rfl⟩, hp i⟩
    have h2 : p j ∈ U :=
      hclopen.connectedComponent_subset h1 (ConnectedComponents.coe_eq_coe'.1 hij.symm)
    obtain ⟨⟨a, ha⟩, hxa⟩ := mem_iUnion.1 h2
    exact ha.symm.trans (Quot.sound (r := r) ⟨p j, hxa, hp j⟩)
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hU.symm ▸ mem_univ x)
    exact ⟨Quot.mk _ j, (hmk hj).symm⟩

/-- The components of a set that is a finite union of connected closed pieces. -/
theorem nonempty_equiv_connectedComponents_of_eq_iUnion {Z : Set X} {B : J → Set X}
    (hc : ∀ j, IsConnected (B j)) (hB : ∀ j, IsClosed (B j)) (hZ : Z = ⋃ j, B j) :
    Nonempty ((Quot fun i j => (B i ∩ B j).Nonempty) ≃ ConnectedComponents Z) := by
  have hsub : ∀ j, B j ⊆ Z := fun j => hZ ▸ subset_iUnion B j
  have h1 : ∀ j, IsConnected (Subtype.val ⁻¹' B j : Set Z) := fun j => by
    obtain ⟨⟨x, hx⟩, hp⟩ := hc j
    refine ⟨⟨⟨x, hsub j hx⟩, hx⟩, ?_⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 (hsub j)]
    exact hp
  have h2 : ⋃ j, (Subtype.val ⁻¹' B j : Set Z) = univ := eq_univ_of_forall fun x => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((Set.ext_iff.1 hZ x).1 x.2)
    exact mem_iUnion.2 ⟨j, hj⟩
  have h3 : (fun i j => (Subtype.val ⁻¹' B i ∩ Subtype.val ⁻¹' B j : Set Z).Nonempty) =
      fun i j => (B i ∩ B j).Nonempty := by
    funext i j
    exact propext ⟨fun ⟨x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨⟨x, hsub i hx.1⟩, hx⟩⟩
  rw [← h3]
  exact nonempty_equiv_connectedComponents h1 (fun j => (hB j).preimage continuous_subtype_val) h2

end FurtherTheorems.TangleCobordism
