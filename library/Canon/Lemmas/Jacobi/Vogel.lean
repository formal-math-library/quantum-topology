import Canon.Jacobi.Vogel
import Canon.Lemmas.Jacobi.InsertAtConnected
import Canon.Lemmas.Jacobi.ConnSum

/-!
# The tripod is an element of `Λ`

The tripod is connected, and a permutation of its legs multiplies its class by the sign of the
permutation.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

/-- The tripod is connected. -/
theorem tripod_connected : tripod.Connected := by
  have h : ∀ l : Fin 3, tripod.Linked (Sum.inl 0) (Sum.inr l) := fun l =>
    Relation.ReflTransGen.single ⟨Sum.inl (0, l), rfl, rfl⟩
  refine ⟨⟨Sum.inl 0⟩, ?_⟩
  have key : ∀ a : Fin 1 ⊕ Fin 3, tripod.Linked (Sum.inl 0) a := by
    rintro (v | l)
    · rw [Subsingleton.elim v 0]
      exact Linked.refl _ _
    · exact h l
  exact fun a b => (key a).symm.trans (key b)

/-- Renaming the legs of the tripod by a permutation is permuting the three half-edges of its
vertex by the inverse permutation. -/
theorem tripod_relabelLegs (σ : Perm (Fin 3)) :
    tripod.relabelLegs σ = tripod.conj (slotPerm (Fin 3) 0 σ⁻¹) := by
  ext x
  rcases x with ⟨v, i⟩ | l
  · rw [Subsingleton.elim v 0, relabelLegs_pair_inl, map_pair]
    have e : (slotPerm (Fin 3) (0 : Fin 1) σ⁻¹).symm (Sum.inl (0, i)) = Sum.inl (0, σ i) := by
      rw [Equiv.symm_apply_eq, slotPerm_inl_self, Perm.inv_def, Equiv.symm_apply_apply]
    rw [e]
    rfl
  · have hl : l = σ (σ⁻¹ l) := by rw [Perm.inv_def, Equiv.apply_symm_apply]
    have e : (slotPerm (Fin 3) (0 : Fin 1) σ⁻¹).symm (Sum.inr l) = Sum.inr l := by
      rw [Equiv.symm_apply_eq, slotPerm_inr]
    rw [map_pair, e]
    nth_rewrite 1 [hl]
    rw [relabelLegs_pair_inr]
    exact (slotPerm_inl_self (L := Fin 3) (0 : Fin 1) σ⁻¹ l).symm

/-- The class of the tripod is an element of `Λ`: it is connected, and a permutation of its legs
multiplies it by the sign of the permutation. -/
theorem tripod_cls_mem_lambda : tripod.cls ℚ ∈ Lambda := by
  refine ⟨tripod_connected.cls_mem, fun σ => ?_⟩
  rw [← cls_relabelLegs, tripod_relabelLegs, cls_conj_slotPerm, Perm.sign_inv, Units.smul_def]

end Diagram

end Jacobi
