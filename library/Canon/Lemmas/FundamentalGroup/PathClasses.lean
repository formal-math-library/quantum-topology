/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.LoopBasis
import Canon.Lemmas.FundamentalGroup.SimplyConnectedUnion
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Classes of paths in a union of open sets

If the open set `V` and its intersection with the open set `U` are simply connected, then there are
the same homotopy classes of paths in `U` and in `U ∪ V`, between any two points of `U`.

## Main results

* `FundamentalGroup.bijective_quotient_map_of_joined`: classes of paths and fundamental groups.
* `FundamentalGroup.bijective_quotient_map_of_union`: the union of two open sets.
-/

open Set Topology

namespace FundamentalGroup

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Classes of loops at the start of a path `δ` are classes of paths with the ends of `δ`. -/
theorem bijective_trans_mk {a b : X} (δ : Path a b) :
    Function.Bijective fun γ : Path.Homotopic.Quotient a a => γ.trans (.mk δ) :=
  Function.bijective_iff_has_inverse.2 ⟨fun γ => γ.trans (.symm (.mk δ)), fun γ => by
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl], fun γ => by
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]⟩

/-- A map that is bijective on the fundamental groups is bijective on classes of paths. -/
theorem bijective_quotient_map_of_joined (f : C(X, Y)) {a b : X} (h : Joined a b)
    (hf : Function.Bijective (map f a)) :
    Function.Bijective fun γ : Path.Homotopic.Quotient a b => γ.map f := by
  obtain ⟨δ⟩ := h
  refine (Function.Bijective.of_comp_iff _ (bijective_trans_mk δ)).1 ?_
  have key : (fun γ : Path.Homotopic.Quotient a b => γ.map f) ∘ (fun γ => γ.trans (.mk δ)) =
      (fun γ => γ.trans (.mk (δ.map f.continuous))) ∘ map f a := funext fun γ => by
    induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans γ δ f.continuous)
  exact key ▸ (bijective_trans_mk (δ.map f.continuous)).comp hf

/-- An embedding whose range is open and closed is bijective on classes of paths. -/
theorem bijective_quotient_map_of_isClopen_range {j : C(X, Y)} (hj : IsEmbedding j)
    (hr : IsClopen (range j)) (a b : X) :
    Function.Bijective fun γ : Path.Homotopic.Quotient a b => γ.map j := by
  by_cases hab : Joined a b
  · exact bijective_quotient_map_of_joined j hab (map_bijective_of_isClopen_range j hj hr a)
  refine ⟨fun γ => (hab ⟨γ.out⟩).elim, fun γ => (hab ?_).elim⟩
  have hγ (t : unitInterval) : γ.out t ∈ range j :=
    (isPreconnected_range γ.out.continuous).subset_isClopen hr
      ⟨j a, ⟨0, γ.out.source⟩, mem_range_self a⟩ (mem_range_self t)
  exact ⟨⟨⟨fun t => hj.toHomeomorph.symm ⟨γ.out t, hγ t⟩, by fun_prop⟩,
    hj.toHomeomorph.symm_apply_eq.2 (Subtype.ext γ.out.source),
    hj.toHomeomorph.symm_apply_eq.2 (Subtype.ext γ.out.target)⟩⟩

/-- The second factor is bijective on classes of paths if and only if the composite is. -/
theorem bijective_quotient_map_comp_iff {f : C(X, Y)} {a b : X} (hf : Function.Bijective
    fun γ : Path.Homotopic.Quotient a b => γ.map f) (g : C(Y, Z)) :
    (Function.Bijective fun γ : Path.Homotopic.Quotient a b => γ.map (g.comp f)) ↔
      Function.Bijective fun γ : Path.Homotopic.Quotient (f a) (f b) => γ.map g := by
  rw [← Function.Bijective.of_comp_iff _ hf]
  exact iff_of_eq (congrArg _ (funext fun γ => Path.Homotopic.Quotient.map_comp))

/-- **Classes of paths in a union.**  If the open set `V` and its intersection with the open set `U`
are simply connected, then `U` and `U ∪ V` have the same classes of paths between points of `U`. -/
theorem bijective_quotient_map_of_union [LocallyPathConnectedSpace X] {j : C(Y, X)}
    (hj : IsOpenEmbedding j) {V : Set X} (hV : IsOpen V) (hU : range j ∪ V = univ)
    (hVs : IsSimplyConnected V) (hW : IsSimplyConnected (range j ∩ V)) (a b : Y) :
    Function.Bijective fun γ : Path.Homotopic.Quotient a b => γ.map j := by
  by_cases hab : Joined (j a) (j b)
  swap
  · exact ⟨fun γ => (hab ⟨(γ.map j).out⟩).elim, fun γ => (hab ⟨γ.out⟩).elim⟩
  -- the path component of `a` and the part of `Y` in it
  let P := pathComponent (j a)
  have hP : IsClopen P := .pathComponent _
  have hja : j a ∈ P := mem_pathComponent_self _
  let i : C(↥(j ⁻¹' P), Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi := bijective_quotient_map_of_isClopen_range (j := i) .subtypeVal
    (Subtype.range_coe ▸ hP.preimage j.continuous : IsClopen (range Subtype.val)) ⟨a, hja⟩ ⟨b, hab⟩
  refine (bijective_quotient_map_comp_iff hi j).1 ?_
  have hji : IsEmbedding (j.comp i) := hj.isEmbedding.comp .subtypeVal
  obtain hV' | ⟨v, hv, hvP⟩ := (V ∩ P).eq_empty_or_nonempty
  · refine bijective_quotient_map_of_isClopen_range hji ?_ _ _
    convert hP
    refine subset_antisymm (range_subset_iff.2 fun w => w.2) fun w hw => ?_
    obtain ⟨y, rfl⟩ := (hU ▸ mem_univ w : w ∈ range j ∪ V).resolve_right fun h =>
      (hV' ▸ ⟨h, hw⟩ : w ∈ (∅ : Set X))
    exact ⟨⟨y, hw⟩, rfl⟩
  have hVP : V ⊆ P := (hVs.isPathConnected.subset_pathComponent hv).trans
    (pathComponent_congr hvP).subset
  let U := range j ∩ P
  have hUV : U ∪ V = P := subset_antisymm (union_subset inter_subset_right hVP) fun w hw =>
    (hU ▸ mem_univ w : w ∈ range j ∪ V).imp_left fun h => ⟨h, hw⟩
  obtain ⟨h₁, h₂⟩ := isPathConnected_union_iff_and_bijective_map_inclusion (U := U)
    (hj.isOpen_range.inter hP.isOpen) hV hVs
    (by rwa [inter_assoc, inter_comm P, inter_eq_left.2 hVP])
  have hc : IsPathConnected U := h₁.1 (hUV ▸ isPathConnected_pathComponent)
  have := isPathConnected_iff_pathConnectedSpace.1 hc
  let e : C(↥(j ⁻¹' P), U) := ⟨fun w => ⟨j w, mem_range_self _, w.2⟩, by fun_prop⟩
  have her : range e = univ := eq_univ_of_forall fun ⟨_, ⟨y, h⟩, hy⟩ =>
    ⟨⟨y, show j y ∈ P from h ▸ hy⟩, Subtype.ext h⟩
  have he := bijective_quotient_map_of_isClopen_range (j := e)
    (.of_comp e.continuous continuous_subtype_val hji) (her ▸ isClopen_univ) ⟨a, hja⟩ ⟨b, hab⟩
  have hk := bijective_quotient_map_of_isClopen_range
    (j := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U ∪ V), X))) .subtypeVal
    (Subtype.range_coe ▸ hUV ▸ hP : IsClopen (range Subtype.val))
  have hu := bijective_quotient_map_of_joined _ (PathConnectedSpace.joined _ (e ⟨b, hab⟩))
    (h₂ hc (e ⟨a, hja⟩))
  exact (bijective_quotient_map_comp_iff he _).2 ((bijective_quotient_map_comp_iff hu _).2 (hk _ _))

end FundamentalGroup
