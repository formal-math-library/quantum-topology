import Canon.Bridge.Proofs.GroupTheory.Splitting

/-!
# Splittings of groups over a subgroup

Some proofs say that a group splits over its subgroup `H` by an isomorphism with an abstract
amalgamated product or HNN extension that carries `H` to the amalgamated or associated subgroup.
Officially the factors and the stable letter lie in the group itself.  The two notions agree.

## Main results

* `Published3.Links.hasNontrivialSplittingOver_iff`: the two notions of a splitting agree.
-/

universe u

namespace Published3.Links

variable {G : Type u} [Group G]

/-- If a group is the amalgamated product of two proper subgroups, then neither of them is their
intersection. -/
theorem not_surjective_inclusion {K : Bool → Subgroup G} (h : ∀ i, K i ≠ ⊤)
    (hK : Function.Surjective (Group.amalgamHom K)) (i : Bool) :
    ¬ Function.Surjective (Subgroup.inclusion (iInf_le K i)) := fun hs => by
  have hle : ∀ j, K j ≤ K (!i) := fun j => by
    rcases Bool.eq_or_eq_not j i with rfl | rfl
    · intro y hy
      obtain ⟨z, hz⟩ := hs ⟨y, hy⟩
      rw [← show (z : G) = y from congrArg Subtype.val hz]
      exact Subgroup.mem_iInf.1 z.2 _
    · exact le_rfl
  have key : ∀ y, Group.amalgamHom K y ∈ K (!i) := fun y => by
    induction y using Monoid.PushoutI.induction_on with
    | of j y => exact hle j y.2
    | base y => exact Subgroup.mem_iInf.1 y.2 _
    | mul y z hy hz => exact map_mul (Group.amalgamHom K) y z ▸ mul_mem hy hz
  exact h _ (top_le_iff.1 fun x _ => (hK x).elim fun y hy => hy ▸ key y)

/-- **Splittings of a group.** A group splits nontrivially over a subgroup `H`, by an isomorphism
with an abstract amalgamated product or HNN extension, exactly when it splits over `H` along
subgroups of its own. -/
theorem hasNontrivialSplittingOver_iff (H : Subgroup G) :
    Canon.CharacterVariety.HasNontrivialSplittingOver G H ↔ Group.SplitsOver H := by
  refine ⟨fun h => h.splitsOver, ?_⟩
  rintro (⟨K, h₁, h₂, rfl, hK⟩ | ⟨A, C₁, C₂, φ, t, ht, rfl, hA⟩)
  · refine Or.inl ⟨fun i => K i, fun _ => inferInstance, ↥(⨅ i, K i), inferInstance,
      fun i => Subgroup.inclusion (iInf_le K i), fun i => ⟨Subgroup.inclusion_injective _,
        not_surjective_inclusion (Bool.forall_bool.2 ⟨h₂, h₁⟩) hK.2 i⟩,
      (MulEquiv.ofBijective _ hK).symm, ?_⟩
    ext x
    exact ⟨fun hx => ⟨⟨x, hx⟩, (MulEquiv.eq_symm_apply _).2 rfl⟩,
      fun ⟨y, hy⟩ => (MulEquiv.eq_symm_apply _).1 hy ▸ y.2⟩
  · refine Or.inr ⟨A, inferInstance, C₁, C₂, φ, (MulEquiv.ofBijective _ hA).symm, ?_⟩
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, (MulEquiv.eq_symm_apply _).2 (HNNExtension.lift_of _ _ ht a)⟩
    · rintro ⟨a, ha, hx⟩
      exact ⟨a, ha, (HNNExtension.lift_of _ _ ht a).symm.trans ((MulEquiv.eq_symm_apply _).1 hx)⟩

end Published3.Links
