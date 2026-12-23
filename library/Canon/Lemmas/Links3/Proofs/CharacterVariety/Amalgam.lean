/-
Two descriptions of nontrivial amalgams.
-/
import Canon.Other.Proofs.CharacterVariety.Splitting
import Canon.Lemmas.GroupTheory.Splitting
import Canon.Published3.GroupTheory.Amalgam

/-!
# Two descriptions of nontrivial amalgams

`Canon.CharacterVariety.IsNontrivialAmalgamOver G C` asks for an isomorphism from the group `G` to
an abstract amalgamated product, under which `C` corresponds to the amalgamated subgroup.
`Published3.IsAmalgamOver C` asks for two subgroups of `G` that have `G` as their product
amalgamated along their intersection `C`.  Both say the same.

## Main result

* `Published3.Links.Amalgam.isNontrivialAmalgamOver_iff`
-/

namespace Published3.Links.Amalgam

universe u

variable {G : Type u} [Group G]

/-- If a group is the amalgam of two proper subgroups, both are larger than their intersection:
together they generate the group. -/
theorem ne_iInf {K : Bool → Subgroup G} (hK : ∀ i, K i ≠ ⊤)
    (h : Function.Surjective (Group.amalgamHom K)) (i : Bool) : K i ≠ ⨅ j, K j := fun hi => by
  have hs : K true ⊔ K false = ⊤ := Monoid.PushoutI.sup_eq_top_of_surjective K _
    (Monoid.PushoutI.lift_subtype_of K) h
  have hle : K i ≤ K !i := hi ▸ iInf_le K _
  cases i
  · exact hK true ((sup_eq_left.2 hle).symm.trans hs)
  · exact hK false ((sup_eq_right.2 hle).symm.trans hs)

/-- A group is isomorphic to an amalgamated product along `C`, proper on both sides, exactly when
it is the amalgam of two of its subgroups along their intersection `C`, and both are larger than
`C`. -/
theorem isNontrivialAmalgamOver_iff (C : Subgroup G) :
    Canon.CharacterVariety.IsNontrivialAmalgamOver G C ↔ IsAmalgamOver C := by
  constructor
  · rintro ⟨K, _, H, _, φ, hφ, e, rfl⟩
    obtain ⟨L, h₁, h₂, h₃, hb⟩ := Monoid.PushoutI.exists_subgroups_of_mulEquiv
      (fun i => (hφ i).1) (fun i => (hφ i).2) e.symm
    refine ⟨L, fun i => ?_, h₃.trans (Subgroup.comap_equiv_eq_map_symm e _).symm, hb⟩
    have h := ne_iInf (Bool.forall_bool.2 ⟨h₂, h₁⟩) hb.2 i
    rw [h₃] at h
    exact fun hi => h (hi.trans (Subgroup.comap_equiv_eq_map_symm e _))
  · rintro ⟨L, hL, rfl, hb⟩
    have hbase := Monoid.PushoutI.apply_base_of_apply_of L (Group.amalgamHom L)
      (Monoid.PushoutI.lift_subtype_of L)
    refine ⟨fun i => L i, inferInstance, (⨅ i, L i : Subgroup G), inferInstance,
      fun i => Subgroup.inclusion (iInf_le L i), fun i => ⟨Subgroup.inclusion_injective _,
        fun hs => hL i (le_antisymm (fun x hx => ?_) (iInf_le L i))⟩,
      (MulEquiv.ofBijective (Group.amalgamHom L) hb).symm, SetLike.ext fun x => ?_⟩
    · obtain ⟨y, hy⟩ := hs ⟨x, hx⟩
      have hyx : (y : G) = x := congrArg Subtype.val hy
      exact hyx ▸ y.2
    · have hx := (MulEquiv.ofBijective (Group.amalgamHom L) hb).apply_symm_apply x
      constructor
      · exact fun h => ⟨⟨x, h⟩, hb.1 ((hbase ⟨x, h⟩).trans hx.symm)⟩
      · rintro ⟨y, hy⟩
        have h : (y : G) = x := (hbase y).symm.trans ((congrArg (Group.amalgamHom L) hy).trans hx)
        exact h ▸ y.2

end Published3.Links.Amalgam
