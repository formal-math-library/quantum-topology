/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SharedLemmasB.ClassifyingSpaces.JoinMaps
import Canon.Lemmas.KTheory.Transgression.UniversalTorsor

/-!
# The orbit map of a universal free space

A universal free space of a topological group, a free cell complex that is contractible, has an
equivariant map to Milnor's join.  So its orbit map is a numerable principal bundle, and the two
descriptions of the bundle `EG → BG` agree.

## Main results

* `IsUniversalPrincipalBundle.homeomorph_comp`: a homeomorphism of the base.
* `TopGSpace.IsUniversalFree.isUniversalPrincipalBundle`: the orbit map.
-/

open Supplements Topology

universe u v w

/-- The composite of a universal principal bundle with a homeomorphism of the bases is one. -/
theorem IsUniversalPrincipalBundle.homeomorph_comp {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Y : Type w} {B B' : Type v} [TopologicalSpace Y] [TopologicalSpace B]
    [TopologicalSpace B'] [MulAction G Y] {ξ : Y → B} (h : IsUniversalPrincipalBundle G ξ)
    (e : B ≃ₜ B') : IsUniversalPrincipalBundle G (e ∘ ξ) := by
  obtain ⟨⟨ι, ρ, t, ht⟩, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨⟨ι, ⟨fun i => (ρ i).comp e.symm, ρ.locallyFinite.preimage_continuous e.symm.continuous,
    fun i b => ρ.nonneg i _, fun b _ => ρ.sum_eq_one (Set.mem_univ _), fun b => ρ.sum_le_one _⟩,
    fun i => (t i).homeomorphComp e, fun i => ⟨?_, fun y hy g => ?_⟩⟩, h₁,
    fun y y' => e.injective.eq_iff.trans (h₂ y y'), e.isQuotientMap.comp h₃, h₄⟩
  · exact (tsupport_comp_subset_preimage _ e.symm.continuous).trans (Set.preimage_mono (ht i).1)
  · obtain ⟨h₅, h₆⟩ := (ht i).2 y hy g
    exact ⟨h₅, congrArg (Prod.map e id) h₆⟩

namespace TopGSpace

attribute [local instance] pointAction continuousSMul_point

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : TopGSpace G}

/-- **The orbit map of a universal free space** is a universal principal bundle. -/
theorem IsUniversalFree.isUniversalPrincipalBundle (hEG : IsUniversalFree G EG) :
    IsUniversalPrincipalBundle G (orbitProj EG) := by
  have : ContractibleSpace EG.obj.V := hEG.2
  obtain ⟨f, hf⟩ := exists_equivariantMap_milnorJoin hEG
  let e : Quotient (MulAction.orbitRel G EG.obj.V) ≃ₜ Action.orbitSpace.obj EG.obj :=
    { toFun := Quotient.lift (orbitProj EG) fun x y ⟨g, hg⟩ =>
        ((orbitProj_eq_iff EG).2 ⟨g, hg⟩).symm
      invFun := Quot.lift (Quotient.mk (MulAction.orbitRel G EG.obj.V)) fun x y ⟨g, hg⟩ =>
        (Quotient.sound (s := MulAction.orbitRel G EG.obj.V) ⟨g, hg⟩).symm
      left_inv := Quotient.ind fun _ => rfl
      right_inv := Quot.ind fun _ => rfl
      continuous_toFun := (orbitProj EG).continuous.quotient_lift _
      continuous_invFun := continuous_quot_lift _ continuous_quotient_mk' }
  exact (SharedLemmasB.isUniversalPrincipalBundle_of_joinMap f hf).homeomorph_comp e

end TopGSpace
