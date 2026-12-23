/-
Adding a simply connected open set along a simply connected common part.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.VanKampenFree
import Canon.Lemmas.Topology.OpenUnionPathConnected

/-!
# Adding a simply connected open set along a simply connected common part

If a space is the union of open sets `U` and `V` with `V` and `U ∩ V` simply connected, then it is
path connected exactly when `U` is, and then the inclusion of `U` induces an isomorphism of
fundamental groups.  The subspace form compares `U` with `U ∪ V` inside an ambient space.

## Main results

* `FundamentalGroup.bijective_map_val_of_isOpen_union`
* `FundamentalGroup.isPathConnected_union_iff_and_bijective_map_inclusion`
-/

open Set Topology

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {U V : Set X}

/-- If `V` and `U ∩ V` are simply connected and `U` is path connected, the inclusion of `U` in
`U ∪ V = X` induces a bijection of fundamental groups. -/
theorem bijective_map_val_of_isOpen_union (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hUc : IsPathConnected U) (hVs : IsSimplyConnected V) (hW : IsSimplyConnected (U ∩ V))
    (x : U) :
    Function.Bijective (map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) x) := by
  have := isPathConnected_iff_pathConnectedSpace.1 hUc
  have : SimplyConnectedSpace V := hVs
  have : SimplyConnectedSpace ↥(U ∩ V) := hW
  obtain ⟨w, hwU, hwV⟩ := hW.nonempty
  obtain ⟨e, he, -⟩ := exists_coprod_mulEquiv_of_isOpen_union hU hV hUV hUc hVs.isPathConnected
    hW.isPathConnected hwU hwV inferInstance
  have hbw : Function.Bijective
      (map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) ⟨w, hwU⟩) := by
    rw [← he, MonoidHom.coe_comp]
    refine e.bijective.comp ⟨Monoid.Coprod.inl_injective, ?_⟩
    intro z
    refine ⟨Monoid.Coprod.fst z, DFunLike.congr_fun (?_ : (Monoid.Coprod.inl.comp
      Monoid.Coprod.fst) = MonoidHom.id _) z⟩
    exact Monoid.Coprod.hom_ext rfl
      (MonoidHom.ext fun v => by rw [Subsingleton.elim v 1, map_one, map_one])
  -- move the base point
  let γ := PathConnectedSpace.somePath (⟨w, hwU⟩ : U) x
  have hsq : (map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) x : _ → _) =
      fundamentalGroupMulEquivOfPath (γ.map continuous_subtype_val) ∘
        map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) ⟨w, hwU⟩ ∘
          (fundamentalGroupMulEquivOfPath γ).symm := by
    funext q
    obtain ⟨q, rfl⟩ := (fundamentalGroupMulEquivOfPath γ).surjective q
    simp only [Function.comp_apply, MulEquiv.symm_apply_apply]
    exact map_fundamentalGroupMulEquivOfPath _ γ q
  rw [hsq]
  exact (fundamentalGroupMulEquivOfPath _).bijective.comp
    (hbw.comp (fundamentalGroupMulEquivOfPath γ).symm.bijective)

/-- Inside an ambient space: for open `U` and `V` with `V` and `U ∩ V` simply connected, `U ∪ V`
is path connected if and only if `U` is, and then the inclusion induces an isomorphism of
fundamental groups. -/
theorem isPathConnected_union_iff_and_bijective_map_inclusion (hU : IsOpen U) (hV : IsOpen V)
    (hVs : IsSimplyConnected V) (hW : IsSimplyConnected (U ∩ V)) :
    (IsPathConnected (U ∪ V) ↔ IsPathConnected U) ∧
      (IsPathConnected U → ∀ x : U, Function.Bijective
        (map (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ V)) x)) := by
  set Y := ↥(U ∪ V)
  set U' : Set Y := Subtype.val ⁻¹' U with hU'
  set V' : Set Y := Subtype.val ⁻¹' V with hV'
  have hval : ∀ {A : Set X} (_ : A ⊆ U ∪ V), (Subtype.val '' (Subtype.val ⁻¹' A : Set Y)) = A :=
    fun {A} hA => by rw [Subtype.image_preimage_coe, inter_eq_right.2 hA]
  have hUV : U' ∪ V' = univ := eq_univ_of_forall fun y => y.2
  have hpc : ∀ {A : Set X} (_ : A ⊆ U ∪ V),
      IsPathConnected (Subtype.val ⁻¹' A : Set Y) ↔ IsPathConnected A := fun {A} hA => by
    exact IsInducing.subtypeVal.isPathConnected_iff.trans (by rw [hval hA])
  have hsc : ∀ {A : Set X} (_ : A ⊆ U ∪ V) (_ : IsSimplyConnected A),
      IsSimplyConnected (Subtype.val ⁻¹' A : Set Y) := fun {A} hA hAs => by
    have : SimplyConnectedSpace A := hAs
    let e : (Subtype.val ⁻¹' A : Set Y) ≃ₜ A :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun a => ⟨⟨a.1, hA a.2⟩, a.2⟩
        left_inv := fun y => rfl
        right_inv := fun a => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact e.toHomotopyEquiv.simplyConnectedSpace
  have hW' : IsSimplyConnected (U' ∩ V') := hsc (inter_subset_left.trans subset_union_left) hW
  have hV's : IsSimplyConnected V' := hsc subset_union_right hVs
  have hU'o : IsOpen U' := hU.preimage continuous_subtype_val
  have hV'o : IsOpen V' := hV.preimage continuous_subtype_val
  refine ⟨⟨fun h => ?_, fun h => h.union hVs.isPathConnected hW.nonempty⟩, fun hUc x => ?_⟩
  · have : PathConnectedSpace Y := isPathConnected_iff_pathConnectedSpace.1 h
    exact (hpc subset_union_left).1
      (HandleCalculus.isPathConnected_left_of_union hU'o hV'o hUV hW'.isPathConnected)
  · let e : C(U, U') := ⟨fun a => ⟨⟨a.1, Or.inl a.2⟩, a.2⟩, by fun_prop⟩
    let e' : U ≃ₜ U' :=
      { toFun := e
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun a => rfl
        right_inv := fun y => rfl
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    have h1 := bijective_map_val_of_isOpen_union hU'o hV'o hUV
      ((hpc subset_union_left).2 hUc) hV's hW' (e x)
    have h2 : Function.Bijective (map (e' : C(U, U')) x) := map_homeomorph_bijective e' x
    have hcomp : (map (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ V)) x : _ → _) =
        (map (⟨Subtype.val, continuous_subtype_val⟩ : C(U', Y)) (e x)) ∘
          (map (e' : C(U, U')) x) := by
      funext q
      induction q using Quotient.inductionOn with
      | h p => rfl
    rw [hcomp]
    exact h1.comp h2

end FundamentalGroup
