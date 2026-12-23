/-
Closure properties of separable subgroups.
-/
import Canon.GroupTheory.SubgroupSeparable
import Canon.GroupTheory.VirtualRetract
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Schreier

/-!
# Closure properties of separable subgroups

Separable subgroups are stable under preimages, intersections, overgroups of finite relative
index, and subgroups of finite index of the ambient group.  Retracts and virtual retracts of
residually finite groups are separable, as are normal subgroups with residually finite quotient.
The property of being LERF is invariant under isomorphisms and under passing to subgroups or
overgroups of finite index.
-/

namespace Subgroup

variable {G G' : Type*} [Group G] [Group G']

/-- A subgroup of finite index is separable. -/
theorem IsSeparable.of_finiteIndex (H : Subgroup G) [H.FiniteIndex] : H.IsSeparable :=
  fun _ hg => ⟨H, inferInstance, le_rfl, hg⟩

/-- The preimage of a separable subgroup is separable. -/
theorem IsSeparable.comap {H : Subgroup G} (hH : H.IsSeparable) (f : G' →* G) :
    (H.comap f).IsSeparable := by
  intro g hg
  obtain ⟨K, hK, hHK, hgK⟩ := hH (f g) hg
  refine ⟨K.comap f, ?_, comap_mono hHK, hgK⟩
  rw [finiteIndex_iff, index_comap]
  have := isFiniteRelIndex_of_finiteIndex (h := hK) (K := f.range)
  exact isFiniteRelIndex_iff_relIndex_ne_zero.1 this

/-- The image of a separable subgroup under an isomorphism is separable. -/
theorem IsSeparable.map_equiv {H : Subgroup G} (hH : H.IsSeparable) (e : G ≃* G') :
    (H.map (e : G →* G')).IsSeparable := by
  rw [map_equiv_eq_comap_symm]
  exact hH.comap _

/-- An intersection of separable subgroups is separable. -/
theorem IsSeparable.iInf {ι : Sort*} {H : ι → Subgroup G} (hH : ∀ i, (H i).IsSeparable) :
    (⨅ i, H i).IsSeparable := by
  intro g hg
  simp only [mem_iInf, not_forall] at hg
  obtain ⟨i, hi⟩ := hg
  obtain ⟨K, hK, hHK, hgK⟩ := hH i g hi
  exact ⟨K, hK, (iInf_le H i).trans hHK, hgK⟩

/-- The intersection of two separable subgroups is separable. -/
theorem IsSeparable.inf {H L : Subgroup G} (hH : H.IsSeparable) (hL : L.IsSeparable) :
    (H ⊓ L).IsSeparable := by
  intro g hg
  rw [mem_inf, not_and_or] at hg
  rcases hg with h | h
  · obtain ⟨K, hK, hle, hgK⟩ := hH g h
    exact ⟨K, hK, inf_le_left.trans hle, hgK⟩
  · obtain ⟨K, hK, hle, hgK⟩ := hL g h
    exact ⟨K, hK, inf_le_right.trans hle, hgK⟩

/-- A subgroup containing a separable subgroup with finite relative index is separable. -/
theorem IsSeparable.of_isFiniteRelIndex {H L : Subgroup G} (hH : H.IsSeparable) (hHL : H ≤ L)
    [H.IsFiniteRelIndex L] : L.IsSeparable := by
  intro g hg
  have : (H.subgroupOf L).FiniteIndex := isFiniteRelIndex_iff_finiteIndex.1 ‹_›
  have key : ∀ q : L ⧸ H.subgroupOf L, ∃ K : Subgroup G,
      K.FiniteIndex ∧ H ≤ K ∧ (q.out : G)⁻¹ * g ∉ K := by
    intro q
    refine hH _ fun hq => hg ?_
    simpa using L.mul_mem q.out.2 (hHL hq)
  choose K hK hHK hgK using key
  have : (⨅ q, K q).FiniteIndex := finiteIndex_iInf hK
  let N := (⨅ q, K q).normalCore
  refine ⟨L ⊔ N, finiteIndex_of_le (le_sup_right : N ≤ L ⊔ N), le_sup_left, fun hgs => ?_⟩
  obtain ⟨l, hl, n, hn, rfl⟩ := (mem_sup_of_normal_right (s := L) (t := N)).1 hgs
  let q : L ⧸ H.subgroupOf L := QuotientGroup.mk (⟨l, hl⟩ : L)
  have hq : (q.out : G)⁻¹ * l ∈ H := by
    have h : q.out⁻¹ * ⟨l, hl⟩ ∈ H.subgroupOf L :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
    simpa [mem_subgroupOf] using h
  refine hgK q ?_
  rw [← mul_assoc]
  exact (K q).mul_mem (hHK q hq) (iInf_le K q (normalCore_le _ hn))

/-- A subgroup that is separable in a subgroup of finite index is separable in the whole group. -/
theorem IsSeparable.map_subtype {K : Subgroup G} [K.FiniteIndex] {H : Subgroup K}
    (hH : H.IsSeparable) : (H.map K.subtype).IsSeparable := by
  intro g hg
  by_cases hgK : g ∈ K
  · obtain ⟨L, hL, hHL, hgL⟩ := hH ⟨g, hgK⟩ fun h => hg ⟨_, h, rfl⟩
    refine ⟨L.map K.subtype, ?_, map_mono hHL, ?_⟩
    · rw [finiteIndex_iff, index_map_subtype]
      exact mul_ne_zero hL.index_ne_zero FiniteIndex.index_ne_zero
    · rintro ⟨x, hx, rfl⟩
      exact hgL hx
  · exact ⟨K, inferInstance, map_subtype_le H, hgK⟩

/-- A subgroup of a subgroup `K` of finite index is separable in the whole group if it is
separable in `K`. -/
theorem IsSeparable.of_subgroupOf {H K : Subgroup G} [K.FiniteIndex] (hHK : H ≤ K)
    (hH : (H.subgroupOf K).IsSeparable) : H.IsSeparable := by
  simpa [map_subgroupOf_eq_of_le hHK] using hH.map_subtype

/-- A subgroup is separable as soon as its intersection with some subgroup of finite index is
separable in that subgroup. -/
theorem IsSeparable.of_subgroupOf_finiteIndex {H K : Subgroup G} [K.FiniteIndex]
    (hH : (H.subgroupOf K).IsSeparable) : H.IsSeparable := by
  have h : (H ⊓ K).IsSeparable :=
    IsSeparable.of_subgroupOf inf_le_right (by rwa [inf_subgroupOf_right])
  have : (H ⊓ K).IsFiniteRelIndex H := by
    have := isFiniteRelIndex_of_finiteIndex (H := K) (K := H)
    rw [isFiniteRelIndex_iff_relIndex_ne_zero] at this ⊢
    rwa [inf_relIndex_left]
  exact h.of_isFiniteRelIndex inf_le_left

/-- A normal subgroup with residually finite quotient is separable. -/
theorem IsSeparable.of_normal_of_residuallyFinite (N : Subgroup G) [N.Normal]
    [Group.ResiduallyFinite (G ⧸ N)] : N.IsSeparable := by
  intro g hg
  obtain ⟨K, hK⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (g : G ⧸ N)
    (mt (QuotientGroup.eq_one_iff g).1 hg)
  refine ⟨K.toSubgroup.comap (QuotientGroup.mk' N), ?_, ?_, hK⟩
  · rw [finiteIndex_iff, index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]
    exact K.isFiniteIndex'.index_ne_zero
  · intro x hx
    simp [(QuotientGroup.eq_one_iff x).2 hx, one_mem]

/-- The kernel of a homomorphism into a residually finite group is separable. -/
theorem IsSeparable.ker [Group.ResiduallyFinite G'] (f : G →* G') : f.ker.IsSeparable := by
  intro g hg
  obtain ⟨K, hK⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (f g) hg
  refine ⟨K.toSubgroup.comap f, ?_, fun x hx => ?_, hK⟩
  · rw [finiteIndex_iff, index_comap]
    have := isFiniteRelIndex_of_finiteIndex (h := K.isFiniteIndex') (K := f.range)
    exact isFiniteRelIndex_iff_relIndex_ne_zero.1 this
  · rw [mem_comap, MonoidHom.mem_ker.1 hx]
    exact one_mem _

/-- A retract of a residually finite group is separable. -/
theorem IsSeparable.of_retraction [Group.ResiduallyFinite G] {A : Subgroup G} (r : G →* A)
    (hr : ∀ a : A, r a = a) : A.IsSeparable := by
  intro g hg
  have hne : (r g : G)⁻¹ * g ≠ 1 := fun h => hg (inv_mul_eq_one.1 h ▸ (r g).2)
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hne
  let φ : G →* G ⧸ N.toSubgroup := QuotientGroup.mk' _
  let f : G →* G := A.subtype.comp r
  have : N.toSubgroup.FiniteIndex := N.isFiniteIndex'
  refine ⟨φ.eqLocus (φ.comp f), ?_, fun a ha => ?_, fun h => hN ?_⟩
  · have : (N.toSubgroup.comap f).FiniteIndex := by
      rw [finiteIndex_iff, index_comap]
      have := isFiniteRelIndex_of_finiteIndex (H := N.toSubgroup) (K := f.range)
      exact isFiniteRelIndex_iff_relIndex_ne_zero.1 this
    refine finiteIndex_of_le (H := N.toSubgroup ⊓ N.toSubgroup.comap f) fun x hx => ?_
    change φ x = φ (f x)
    exact ((QuotientGroup.eq_one_iff x).2 hx.1).trans
      ((QuotientGroup.eq_one_iff (f x)).2 hx.2).symm
  · change φ a = φ (A.subtype (r a))
    rw [hr ⟨a, ha⟩]
    rfl
  · exact QuotientGroup.eq.1 (Eq.symm h)

/-- A virtual retract of a residually finite group is separable. -/
theorem IsVirtualRetract.isSeparable [Group.ResiduallyFinite G] {A : Subgroup G}
    (hA : A.IsVirtualRetract) : A.IsSeparable := by
  obtain ⟨K, hAK, r, hK, hr⟩ := hA
  refine IsSeparable.of_subgroupOf hAK (IsSeparable.of_retraction
    ((subgroupOfEquivOfLe hAK).symm.toMonoidHom.comp r) fun a => ?_)
  exact (subgroupOfEquivOfLe hAK).symm_apply_eq.2 (hr ⟨a.1.1, a.2⟩)

end Subgroup

namespace Group

variable {G G' : Type*} [Group G] [Group G']

/-- The property of being LERF is invariant under isomorphisms. -/
theorem IsLERF.of_mulEquiv (h : IsLERF G) (e : G ≃* G') : IsLERF G' := by
  intro H hH
  have h' : (H.map e.symm.toMonoidHom).IsSeparable := h _ ((Subgroup.fg_iff_submonoid_fg _).2 (((Subgroup.fg_iff_submonoid_fg _).1 hH).map
    e.symm.toMonoidHom))
  simpa [Subgroup.map_map] using h'.map_equiv e

/-- A group with a LERF subgroup of finite index is LERF. -/
theorem IsLERF.of_finiteIndex {K : Subgroup G} [K.FiniteIndex] (h : IsLERF K) : IsLERF G := by
  intro H hH
  refine Subgroup.IsSeparable.of_subgroupOf_finiteIndex (K := K) (h _ ?_)
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).2 hH
  have h1 : (K.subgroupOf H).FG :=
    (Group.fg_iff_subgroup_fg (K.subgroupOf H)).1
    (Subgroup.fg_of_index_ne_zero _)
  rw [Subgroup.fg_iff_submonoid_fg] at h1 ⊢
  refine Submonoid.FG.map_injective K.subtype K.subtype_injective ?_
  rw [← Subgroup.map_toSubmonoid, Subgroup.subgroupOf_map_subtype, inf_comm,
    ← Subgroup.subgroupOf_map_subtype, Subgroup.map_toSubmonoid]
  exact h1.map H.subtype

/-- Every subgroup of a LERF group is LERF. -/
theorem IsLERF.subgroup (h : IsLERF G) (K : Subgroup G) : IsLERF K := by
  intro H hH
  have := (h (H.map K.subtype) ((Subgroup.fg_iff_submonoid_fg _).2
    (((Subgroup.fg_iff_submonoid_fg _).1 hH).map K.subtype))).comap K.subtype
  rwa [Subgroup.comap_map_eq_self_of_injective K.subtype_injective] at this

/-- A residually finite group is LERF if each of its finitely generated subgroups is either a
virtual retract, or contains with finite index the kernel of a homomorphism from a subgroup of
finite index to a residually finite group. -/
theorem isLERF_of_isVirtualRetract_or_ker [ResiduallyFinite G] {Q : Type*} [Group Q]
    [ResiduallyFinite Q]
    (h : ∀ H : Subgroup G, H.FG → H.IsVirtualRetract ∨
      ∃ (K : Subgroup G) (f : K →* Q), K.FiniteIndex ∧ f.ker.map K.subtype ≤ H ∧
        (f.ker.map K.subtype).IsFiniteRelIndex H) :
    IsLERF G := by
  intro H hH
  rcases h H hH with hr | ⟨K, f, hK, hle, hfin⟩
  · exact hr.isSeparable
  · exact (Subgroup.IsSeparable.ker f).map_subtype.of_isFiniteRelIndex hle

end Group
