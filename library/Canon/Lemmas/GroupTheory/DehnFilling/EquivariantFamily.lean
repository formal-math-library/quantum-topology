/-
Equivariant families of deep subgroups of stabilisers.
-/
import Canon.Lemmas.GroupTheory.DehnFilling.Family
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Equivariant families of subgroups of stabilisers

Finitely many subgroups of finite index of stabilisers are contained in the members of one
equivariant family of subgroups of finite index of all the stabilisers: at a representative take
the normal core of the conjugates that fall there, and carry it around.

## Main results

* `DehnFilling.exists_equivariant_family`
* `DehnFilling.exists_finiteIndex_avoiding`: deep subgroups of a residually finite stabiliser.
-/

open MulAction

namespace DehnFilling

variable {G : Type*} [Group G] {α : Type*} [MulAction G α]

/-- **Equivariant families.** Finitely many subgroups of finite index of stabilisers contain the
members of an equivariant family of subgroups of finite index. -/
theorem exists_equivariant_family {ι : Type*} [Finite ι] (f : ι → α) (V : ι → Subgroup G)
    (hV : ∀ i, (V i).relIndex (stabilizer G (f i)) ≠ 0) :
    ∃ N : α → Subgroup G, (∀ a, N a ≤ stabilizer G a) ∧
      (∀ (g : G) a, ∀ h ∈ N a, g * h * g⁻¹ ∈ N (g • a)) ∧
      (∀ a, (N a).relIndex (stabilizer G a) ≠ 0) ∧ ∀ i, N (f i) ≤ V i := by
  classical
  choose u hu using fun a : α => carrier_nonempty (G := G) a
  let C : α → Subgroup G := fun r =>
    stabilizer G r ⊓ ⨅ i : ι, ⨅ _ : orbitRep G (f i) = r,
      (V i).map (MulAut.conj (u (f i))⁻¹).toMonoidHom
  have hC : ∀ r : α, (C r).relIndex (stabilizer G r) ≠ 0 := fun r => by
    simp only [C]
    rw [Subgroup.inf_relIndex_left]
    refine Subgroup.relIndex_iInf_ne_zero fun i => ?_
    by_cases h : orbitRep G (f i) = r
    · rw [iInf_pos h]
      have hr : stabilizer G r =
          (stabilizer G (f i)).map (MulAut.conj (u (f i))⁻¹).toMonoidHom := by
        rw [← stabilizer_smul_eq_stabilizer_map_conj]
        refine congrArg _ ?_
        rw [← h, eq_inv_smul_iff]
        exact hu (f i)
      rw [hr, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj _).injective]
      exact hV i
    · rw [iInf_neg h, Subgroup.relIndex_top_left]
      exact one_ne_zero
  let core : α → Subgroup G := fun r =>
    (((C r).subgroupOf (stabilizer G r)).normalCore).map (stabilizer G r).subtype
  have hcore : ∀ r : α, ∀ y ∈ stabilizer G r, ∀ h ∈ core r, y * h * y⁻¹ ∈ core r := by
    rintro r y hy _ ⟨h, hh, rfl⟩
    exact ⟨⟨y, hy⟩ * h * ⟨y, hy⟩⁻¹,
      (Subgroup.normalCore_normal _).conj_mem h hh ⟨y, hy⟩, rfl⟩
  have hwd : ∀ a : α, ∀ x ∈ carrier G a, ∀ h : G,
      x⁻¹ * h * x ∈ core (orbitRep G a) → (u a)⁻¹ * h * u a ∈ core (orbitRep G a) := by
    intro a x hx h hh
    have hy := (mem_carrier_iff (hu a) x).1 hx
    simpa [mul_assoc] using hcore _ _ hy _ hh
  refine ⟨fun a => (core (orbitRep G a)).map (MulAut.conj (u a)).toMonoidHom, fun a => ?_,
    fun g a => ?_, fun a => ?_, fun i => ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    have hs : h ∈ stabilizer G (orbitRep G a) := Subgroup.map_subtype_le _ hh
    refine (mem_stabilizer_carrier_iff (hu a) _).1 ?_
    simpa [mul_assoc] using hs
  · rintro _ ⟨h, hh, rfl⟩
    refine ⟨(u (g • a))⁻¹ * (g * (u a * h * (u a)⁻¹) * g⁻¹) * u (g • a), ?_, by simp [mul_assoc]⟩
    refine hwd (g • a) (g * u a) ?_ _ ?_
    · rw [carrier_smul]
      exact Set.smul_mem_smul_set (hu a)
    · simpa [mul_assoc, orbitRep_smul] using hh
  · have hs : stabilizer G a =
        (stabilizer G (orbitRep G a)).map (MulAut.conj (u a)).toMonoidHom := by
      rw [← stabilizer_smul_eq_stabilizer_map_conj]
      exact congrArg _ (hu a).symm
    rw [hs, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj _).injective]
    simp only [core, Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective (stabilizer G (orbitRep G a)).subtype_injective]
    have : (Subgroup.comap (stabilizer G (orbitRep G a)).subtype (C (orbitRep G a))).FiniteIndex :=
      ⟨hC (orbitRep G a)⟩
    exact Subgroup.FiniteIndex.index_ne_zero
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨k, hk, rfl⟩ := hh
    have h1 : (k : G) ∈ C (orbitRep G (f i)) := (Subgroup.normalCore_le ((C (orbitRep G (f i))).subgroupOf (stabilizer G (orbitRep G (f i))))) hk
    obtain ⟨v, hv, he⟩ := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 h1).2 i) rfl
    rw [show ((stabilizer G (orbitRep G (f i))).subtype k) = (k : G) from rfl, ← he]
    simpa [mul_assoc] using hv

/-- A stabiliser that is residually finite has a subgroup of finite index avoiding a finite set
of nontrivial elements. -/
theorem exists_finiteIndex_avoiding (a : α) [Group.ResiduallyFinite (stabilizer G a)]
    (F : Finset G) (hF : 1 ∉ F) :
    ∃ V : Subgroup G, V.relIndex (stabilizer G a) ≠ 0 ∧ ∀ h ∈ F, h ∉ V ⊓ stabilizer G a := by
  classical
  let E : Set (stabilizer G a) := {x | (x : G) ∈ F}
  have hE : E.Finite := F.finite_toSet.preimage Subtype.val_injective.injOn
  have hex : ∀ x : E, ∃ W : Subgroup (stabilizer G a), W.FiniteIndex ∧ (x : stabilizer G a) ∉ W :=
    fun x => Group.residuallyFinite_iff_exists_finiteIndex.1 inferInstance x.1 fun h => hF (by
      have := x.2
      simpa [E, h] using this)
  choose W hW hnot using hex
  have : Finite E := hE.to_subtype
  have hfi : (⨅ x, W x).FiniteIndex := Subgroup.finiteIndex_iInf hW
  refine ⟨(⨅ x, W x).map (stabilizer G a).subtype, ?_, fun h hh hmem => ?_⟩
  · rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective (stabilizer G a).subtype_injective]
    exact hfi.index_ne_zero
  · obtain ⟨⟨y, hy, rfl⟩, -⟩ := hmem
    exact hnot ⟨y, hh⟩ (Subgroup.mem_iInf.1 hy _)

end DehnFilling
