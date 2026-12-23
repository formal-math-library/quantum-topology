/-
Translations of two-sided sets and virtual fibre subgroups.
-/
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Connected.PathConnected

/-!
# Translations of two-sided sets

Let a group act properly on a connected space, let a subgroup `A` leave an open set `U`
invariant, and suppose that the frontier of `U` lies in a connected set made of the
`A`-translates of a compact set, while neither side of it does.  An element that normalises `A`,
changes `U` by a set of this small kind and moves the connected set off itself carries the closure
of `U` into `U`, or does so backwards.  It therefore has infinite order modulo `A`, and `A`
together with it is cocompact, hence of finite index.

## Main results

* `isPreconnected_union_of_frontier_subset`
* `Hyperbolic.Covering.image_closure_subset_or`
* `Hyperbolic.Covering.exists_finiteIndex_ker_eq`
-/

open Set
open scoped Pointwise symmDiff

/-- In a connected space an open set together with a connected set containing its frontier is
connected. -/
theorem isPreconnected_union_of_frontier_subset {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {U K : Set X} (hU : IsOpen U) (hK : IsPreconnected K)
    (hne : K.Nonempty) (hfr : frontier U ⊆ K) : IsPreconnected (U ∪ K) := by
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hcover hdisj => ?_
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → U ∪ K ⊆ u ∪ v →
      (U ∪ K) ∩ (u ∩ v) = ∅ → K ⊆ u → U ∪ K ⊆ u := by
    intro u v hu hv hcover hdisj hKu
    have hsep : ∀ x ∈ U ∪ K, x ∈ u → x ∉ v := fun x hx hxu hxv =>
      (hdisj ▸ (⟨hx, hxu, hxv⟩ : x ∈ (U ∪ K) ∩ (u ∩ v)) : x ∈ (∅ : Set X)).elim
    have hclosed : IsClosed (U ∩ v) := by
      refine closure_subset_iff_isClosed.1 fun p hp => ?_
      have hpUK : p ∈ U ∪ K := by
        by_cases hpU : p ∈ U
        · exact Or.inl hpU
        · exact Or.inr (hfr (hU.frontier_eq ▸ ⟨closure_mono inter_subset_left hp, hpU⟩))
      have hpu : p ∉ u := fun hpu => by
        obtain ⟨z, hzu, hzU, hzv⟩ := mem_closure_iff.1 hp u hu hpu
        exact hsep z (Or.inl hzU) hzu hzv
      have hpv := (hcover hpUK).resolve_left hpu
      exact ⟨hpUK.resolve_right fun hpK => hpu (hKu hpK), hpv⟩
    rcases isClopen_iff.1 ⟨hclosed, hU.inter hv⟩ with h | h
    · exact fun x hx => hx.elim
        (fun hxU => (hcover hx).resolve_right fun hxv =>
          (h ▸ (⟨hxU, hxv⟩ : x ∈ U ∩ v) : x ∈ (∅ : Set X)).elim) fun hxK => hKu hxK
    · obtain ⟨k, hk⟩ := hne
      exact (hsep k (Or.inr hk) (hKu hk) (h.symm ▸ mem_univ k : k ∈ U ∩ v).2).elim
  rcases isPreconnected_iff_subset_of_disjoint.1 hK u v hu hv
      (subset_union_right.trans hcover) (subset_empty_iff.1
        ((inter_subset_inter_left _ subset_union_right).trans hdisj.le)) with h | h
  · exact Or.inl (key u v hu hv hcover hdisj h)
  · exact Or.inr (key v u hv hu (union_comm v u ▸ hcover) (inter_comm v u ▸ hdisj) h)

namespace Hyperbolic.Covering

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- A connected set that misses the frontier of an open set lies on one side of it. -/
theorem subset_or_subset_compl_closure (hU : IsOpen U) {S : Set X} (hS : IsPreconnected S)
    (hd : Disjoint S (frontier U)) : S ⊆ U ∨ S ⊆ (closure U)ᶜ := by
  refine hS.subset_or_subset hU isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) fun x hx => ?_
  by_cases hxU : x ∈ U
  · exact Or.inl hxU
  · exact Or.inr fun hc => disjoint_left.1 hd hx (hU.frontier_eq ▸ ⟨hc, hxU⟩)

/-- The frontier of the outside of a set lies in the frontier of the set. -/
theorem frontier_compl_closure_subset : frontier (closure U)ᶜ ⊆ frontier U :=
  (frontier_compl _).le.trans frontier_closure_subset

variable [PreconnectedSpace X] {K : Set X}

/-- A homeomorphism that moves a connected set containing the frontier off itself and changes
`U` by a small set nests the closure of `U` strictly into `U`, forwards or backwards. -/
theorem image_closure_subset_or (hU : IsOpen U) (hK : IsPreconnected K) (hne : K.Nonempty)
    (hfr : frontier U ⊆ K) {Small : Set X → Prop}
    (hmono : ∀ {S T : Set X}, S ⊆ T → Small T → Small S) (hnU : ¬Small U)
    (hnUc : ¬Small (closure U)ᶜ) (g : X ≃ₜ X) (hd : Disjoint (g '' K) K)
    (hsmall : Small ((g '' U) ∆ U)) : g '' closure U ⊆ U ∨ closure U ⊆ g '' U := by
  set V := g '' U with hV
  set L := g '' K with hL
  have hVo : IsOpen V := g.isOpenMap U hU
  have hfrV : frontier V ⊆ L := by
    rw [hV, ← g.image_frontier]
    exact image_mono hfr
  have hLc : IsPreconnected L := hK.image g g.continuous.continuousOn
  have hLne : L.Nonempty := hne.image g
  obtain ⟨k, hk⟩ := hne
  obtain ⟨l, hl⟩ := hLne
  have hout : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
  have hUK := isPreconnected_union_of_frontier_subset hU hK ⟨k, hk⟩ hfr
  rcases subset_or_subset_compl_closure hU hLc (hd.mono_right hfr) with hLU | hLU <;>
    rcases subset_or_subset_compl_closure hVo hK (hd.symm.mono_right hfrV) with hKV | hKV
  · -- the outside of `U` would lie in the small set
    have h := isPreconnected_union_of_frontier_subset hout hK ⟨k, hk⟩
      (frontier_compl_closure_subset.trans hfr)
    rcases subset_or_subset_compl_closure hVo h (disjoint_left.2 fun x hx hxV => by
      rcases hx with hx | hx
      · exact hx (subset_closure (hLU (hfrV hxV)))
      · exact disjoint_left.1 hd (hfrV hxV) hx) with h' | h'
    · refine absurd (hmono (fun x hx => ?_) hsmall) hnUc
      exact Or.inl ⟨h' (Or.inl hx), fun hxU => hx (subset_closure hxU)⟩
    · exact absurd (subset_closure (hKV hk)) (h' (Or.inr hk))
  · -- the image of `U` lies strictly inside
    have h := isPreconnected_union_of_frontier_subset hVo hLc ⟨l, hl⟩ hfrV
    rcases subset_or_subset_compl_closure hU h (disjoint_left.2 fun x hx hxU => by
      rcases hx with hx | hx
      · exact hKV (hfr hxU) (subset_closure hx)
      · exact disjoint_left.1 hd hx (hfr hxU)) with h' | h'
    · refine Or.inl ?_
      rw [g.image_closure, closure_eq_self_union_frontier]
      exact union_subset (subset_union_left.trans h') (hfrV.trans hLU)
    · exact absurd (subset_closure (hLU hl)) (h' (Or.inr hl))
  · rcases subset_or_subset_compl_closure hVo hUK (disjoint_left.2 fun x hx hxV => by
      rcases hx with hx | hx
      · exact hLU (hfrV hxV) (subset_closure hx)
      · exact disjoint_left.1 hd (hfrV hxV) hx) with h' | h'
    · exact Or.inr ((closure_eq_self_union_frontier U).le.trans
        (union_subset (subset_union_left.trans h') (hfr.trans hKV)))
    · exact absurd (subset_closure (hKV hk)) (h' (Or.inr hk))
  · -- `U` would lie in the small set
    rcases subset_or_subset_compl_closure hVo hUK (disjoint_left.2 fun x hx hxV => by
      rcases hx with hx | hx
      · exact hLU (hfrV hxV) (subset_closure hx)
      · exact disjoint_left.1 hd (hfrV hxV) hx) with h' | h'
    · exact absurd (subset_closure (h' (Or.inr hk))) (hKV hk)
    · refine absurd (hmono (fun x hx => ?_) hsmall) hnU
      exact Or.inr ⟨hx, fun hxV => h' (Or.inl hx) (subset_closure hxV)⟩

section Action

variable {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]
  [ProperlyDiscontinuousSMul G X] {A : Subgroup G}

omit [TopologicalSpace X] [PreconnectedSpace X] [ContinuousConstSMul G X]
  [ProperlyDiscontinuousSMul G X] in
/-- An element normalising `A` carries `A`-translates of a set to `A`-translates. -/
theorem smul_subgroup_smul {g : G} (hg : g ∈ Subgroup.normalizer (A : Set G)) (C : Set X) :
    g • ((A : Set G) • C) ⊆ (A : Set G) • (g • C) := by
  rintro _ ⟨_, ⟨a, ha, c, hc, rfl⟩, rfl⟩
  refine ⟨g * a * g⁻¹, (Subgroup.mem_normalizer_iff.1 hg a).1 ha, g • c, ⟨c, hc, rfl⟩, ?_⟩
  simp [← mul_smul, mul_assoc]

/-- **A virtual fibre from a two-sided set.**  The group acts properly on a path-connected space,
`U` is an open `A`-invariant set with frontier in the connected union of the `A`-translates of a
compact set `C`, and neither `U` nor its outside is covered by the `A`-translates of a compact
set.  If the elements normalising `A` that change `U` only by a set so covered are not in finitely
many cosets of `A`, then `A` is the kernel of a homomorphism onto the integers from a subgroup of
finite index. -/
theorem exists_finiteIndex_ker_eq [PathConnectedSpace X] (hU : IsOpen U)
    (hAU : ∀ a ∈ A, a • U = U) {C : Set X} (hC : IsCompact C)
    (hK : IsPreconnected ((A : Set G) • C)) (hfr : frontier U ⊆ (A : Set G) • C)
    (hnU : ∀ D : Set X, IsCompact D → ¬U ⊆ (A : Set G) • D)
    (hnUc : ∀ D : Set X, IsCompact D → ¬(closure U)ᶜ ⊆ (A : Set G) • D)
    (hinf : ∀ F : Set G, F.Finite → ∃ g ∈ Subgroup.normalizer (A : Set G),
      (∃ D, IsCompact D ∧ (g • U) ∆ U ⊆ (A : Set G) • D) ∧ g ∉ F * (A : Set G)) :
    ∃ (L : Subgroup G) (f : L →* Multiplicative ℤ),
      L.FiniteIndex ∧ Function.Surjective f ∧ f.ker.map L.subtype = A := by
  have hfrne : (frontier U).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty] at h
    rcases isClopen_iff.1 h with h | h
    · exact hnU ∅ isCompact_empty (by simp [h])
    · exact hnUc ∅ isCompact_empty (by simp [h])
  obtain ⟨q₀, hq₀⟩ := hfrne
  -- an element that nests `U` strictly into itself
  obtain ⟨g, hgN, ⟨D, hD, hgD⟩, hgT⟩ := hinf {h : G | ((h • ·) '' C ∩ C).Nonempty}
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image hC hC)
  have hgK : Disjoint (g • ((A : Set G) • C)) ((A : Set G) • C) := by
    rw [disjoint_left]
    rintro _ ⟨_, ⟨a, ha, c, hc, rfl⟩, rfl⟩ ⟨b, hb, c', hc', he⟩
    refine hgT ⟨b⁻¹ * g * a, ⟨c', ⟨c, hc, ?_⟩, hc'⟩, (b⁻¹ * g * a)⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
    · simp only [mul_smul] at he ⊢
      rw [← he, inv_smul_smul]
    · rw [SetLike.mem_coe]
      have : (b⁻¹ * g * a)⁻¹ * g = a⁻¹ * (g⁻¹ * b * g) := by group
      rw [this]
      exact A.mul_mem (A.inv_mem ha) ((Subgroup.mem_normalizer_iff''.1 hgN b).1 hb)
  obtain ⟨x, hxN, hxU, E, hE, hxE⟩ : ∃ x ∈ Subgroup.normalizer (A : Set G),
      x • closure U ⊆ U ∧ ∃ E, IsCompact E ∧ (x • U) ∆ U ⊆ (A : Set G) • E := by
    rcases image_closure_subset_or hU hK ⟨q₀, hfr hq₀⟩ hfr
        (Small := fun S => ∃ D, IsCompact D ∧ S ⊆ (A : Set G) • D)
        (fun hST ⟨D, hD, h⟩ => ⟨D, hD, hST.trans h⟩) (fun ⟨D, hD, h⟩ => hnU D hD h)
        (fun ⟨D, hD, h⟩ => hnUc D hD h) (Homeomorph.smul g) hgK ⟨D, hD, hgD⟩ with h | h
    · exact ⟨g, hgN, h, D, hD, hgD⟩
    · refine ⟨g⁻¹, inv_mem hgN, ?_, g⁻¹ • D, hD.smul g⁻¹, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact mem_smul_set_iff_inv_smul_mem.1 (h hp)
      · refine subset_trans (fun p hp => ?_) ((smul_set_mono hgD).trans
          (smul_subgroup_smul (inv_mem hgN) D))
        rw [mem_smul_set_iff_inv_smul_mem, inv_inv]
        simp only [mem_symmDiff, mem_smul_set_iff_inv_smul_mem, inv_inv, inv_smul_smul] at hp ⊢
        tauto
  -- its powers
  have hdesc : ∀ m n : ℤ, m < n → x ^ n • closure U ⊆ x ^ m • U := by
    intro m n hmn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + 1 + k := ⟨(n - (m + 1)).toNat, by omega⟩
    clear hmn
    induction k with
    | zero =>
      rw [Nat.cast_zero, add_zero, zpow_add_one, mul_smul]
      exact smul_set_mono hxU
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, zpow_add_one, mul_smul]
      exact (smul_set_mono (hxU.trans subset_closure)).trans ih
  have hpow : ∀ n : ℤ, x ^ n ∈ A → n = 0 := by
    intro n hn
    have hq : q₀ ∉ U := (hU.frontier_eq ▸ hq₀ : q₀ ∈ closure U \ U).2
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h | h
    · have := hdesc n 0 h
      rw [hAU _ hn, zpow_zero, one_smul] at this
      exact hq (this (frontier_subset_closure hq₀))
    · have := hdesc 0 n h
      rw [zpow_zero, one_smul] at this
      refine hq (mem_of_subset_of_mem ?_ (frontier_subset_closure hq₀))
      rwa [← closure_smul (x ^ n) U, hAU _ hn] at this
  have hxnN : ∀ n : ℤ, x ^ n ∈ Subgroup.normalizer (A : Set G) := fun n => zpow_mem hxN n
  -- the translates of the region between `U` and its image cover the space
  have hcover : ∀ p : X, ∃ n : ℤ, ∃ a ∈ A, ∃ e ∈ E, x ^ n • a • e = p := by
    intro p
    set P := range (PathConnectedSpace.somePath p q₀) with hP
    have hPc : IsPreconnected P := isPreconnected_range (Path.continuous _)
    have hfin : {n : ℤ | (x ^ n • ((A : Set G) • C) ∩ P).Nonempty}.Finite := by
      have hT := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) hC
        (isCompact_range (PathConnectedSpace.somePath p q₀).continuous)
      refine (hT.biUnion fun h _ => (Set.Subsingleton.finite (s := {n : ℤ | h⁻¹ * x ^ n ∈ A})
        fun m hm n hn => ?_)).subset fun n hn => ?_
      · have := A.mul_mem (A.inv_mem hm) hn
        rw [show (h⁻¹ * x ^ m)⁻¹ * (h⁻¹ * x ^ n) = x ^ (n - m) by group] at this
        exact (sub_eq_zero.1 (hpow _ this)).symm
      · obtain ⟨_, ⟨_, ⟨a, ha, c, hc, rfl⟩, rfl⟩, hz⟩ := hn
        refine mem_biUnion (x := x ^ n * a) ⟨_, ⟨c, hc, mul_smul _ _ c⟩, hz⟩ ?_
        show (x ^ n * a)⁻¹ * x ^ n ∈ A
        simpa [mul_assoc] using A.inv_mem ha
    obtain ⟨B, hB⟩ := (hfin.image Int.natAbs).bddAbove
    set N : ℕ := B + 1 with hN
    have hfar : ∀ n : ℤ, n.natAbs = N → Disjoint P (frontier (x ^ n • U)) := by
      intro n hn
      rw [disjoint_left]
      intro z hzP hz
      have hmem : (x ^ n • ((A : Set G) • C) ∩ P).Nonempty := ⟨z, ?_, hzP⟩
      · have := hB ⟨n, hmem, rfl⟩
        omega
      · refine smul_set_mono hfr ?_
        show z ∈ Homeomorph.smul (x ^ n) '' frontier U
        rw [Homeomorph.image_frontier]
        exact hz
    have hup : p ∉ x ^ (N : ℤ) • U := by
      intro hp
      rcases subset_or_subset_compl_closure (hU.smul (x ^ (N : ℤ))) hPc
          (hfar N (by simp)) with h | h
      · refine (hU.frontier_eq ▸ hq₀ : q₀ ∈ closure U \ U).2 ?_
        have := hdesc 0 N (by omega) (smul_set_mono subset_closure (h ⟨1, Path.target _⟩))
        rwa [zpow_zero, one_smul] at this
      · exact h ⟨0, Path.source _⟩ (subset_closure hp)
    have hdown : p ∈ x ^ (-N : ℤ) • U := by
      have hq : q₀ ∈ x ^ (-N : ℤ) • U := by
        have := hdesc (-N) 0 (by omega)
        rw [zpow_zero, one_smul] at this
        exact this (frontier_subset_closure hq₀)
      rcases subset_or_subset_compl_closure (hU.smul (x ^ (-N : ℤ))) hPc
          (hfar _ (by simp)) with h | h
      · exact h ⟨0, Path.source _⟩
      · exact absurd (subset_closure hq) (h ⟨1, Path.target _⟩)
    obtain ⟨n, hn, hn'⟩ : ∃ n : ℤ, p ∈ x ^ n • U ∧ p ∉ x ^ (n + 1) • U := by
      by_contra hne
      push Not at hne
      refine hup ?_
      have : ∀ k : ℕ, p ∈ x ^ (-N + k : ℤ) • U := fun k => by
        induction k with
        | zero => simpa using hdown
        | succ k ih => simpa [add_assoc] using hne _ ih
      simpa using this (N + N)
    rw [mem_smul_set_iff_inv_smul_mem] at hn hn'
    have : (x ^ n)⁻¹ • p ∈ (x • U) ∆ U := by
      refine Or.inr ⟨hn, fun h => hn' ?_⟩
      rw [mem_smul_set_iff_inv_smul_mem] at h
      rwa [zpow_add_one, mul_inv_rev, mul_smul]
    obtain ⟨a, ha, e, he, hae⟩ := hxE this
    exact ⟨n, a, ha, e, he, by simp only [hae, smul_inv_smul]⟩
  -- the subgroup that `A` and the element generate
  let L : Subgroup G :=
    { carrier := {y | ∃ a ∈ A, ∃ n : ℤ, y = a * x ^ n}
      one_mem' := ⟨1, A.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, m, rfl⟩ ⟨b, hb, n, rfl⟩
        exact ⟨a * (x ^ m * b * (x ^ m)⁻¹),
          A.mul_mem ha ((Subgroup.mem_normalizer_iff.1 (hxnN m) b).1 hb), m + n, by group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, m, rfl⟩
        refine ⟨x ^ (-m) * a⁻¹ * (x ^ (-m))⁻¹,
          (Subgroup.mem_normalizer_iff.1 (hxnN (-m)) a⁻¹).1 (A.inv_mem ha), -m, by group⟩ }
  have huniq : ∀ {a b : G} {m n : ℤ}, a ∈ A → b ∈ A → a * x ^ m = b * x ^ n → m = n := by
    intro a b m n ha hb h
    have : x ^ (n - m) = b⁻¹ * a := by
      rw [show b⁻¹ * a = b⁻¹ * (a * x ^ m) * (x ^ m)⁻¹ by group, h]
      group
    exact (sub_eq_zero.1 (hpow _ (this ▸ A.mul_mem (A.inv_mem hb) ha))).symm
  choose α hα ν hν using fun y : L => y.2
  let f : L →* Multiplicative ℤ := MonoidHom.mk' (fun y => Multiplicative.ofAdd (ν y)) fun y z =>
    congrArg Multiplicative.ofAdd (huniq (hα (y * z))
      (A.mul_mem (hα y) ((Subgroup.mem_normalizer_iff.1 (hxnN (ν y)) _).1 (hα z)))
      ((hν (y * z)).symm.trans (by
        simp only [Subgroup.coe_mul, hν y, hν z, toAdd_ofAdd]; group)))
  refine ⟨L, f, ?_, fun k => ⟨⟨x ^ k.toAdd, 1, A.one_mem, k.toAdd, by simp⟩,
    congrArg Multiplicative.ofAdd (huniq (hα _) A.one_mem ((hν _).symm.trans (one_mul _).symm))⟩,
    ?_⟩
  · have hFfin : {h : G | ((h • ·) '' {q₀} ∩ E).Nonempty}.Finite :=
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image isCompact_singleton hE
    have : Finite (G ⧸ L) := by
      rw [← finite_univ_iff]
      refine (hFfin.image fun h => (QuotientGroup.mk h⁻¹ : G ⧸ L)).subset fun y _ => ?_
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨n, a, ha, e, he, hp⟩ := hcover (k⁻¹ • q₀)
      refine ⟨(x ^ n * a)⁻¹ * k⁻¹, ⟨e, ⟨q₀, rfl, ?_⟩, he⟩, ?_⟩
      · simp [mul_smul, ← hp]
      · simp only [mul_inv_rev, inv_inv]
        refine QuotientGroup.eq.2 ?_
        rw [show (k * (x ^ n * a))⁻¹ * k = (x ^ n * a)⁻¹ by group]
        exact L.inv_mem ⟨x ^ n * a * (x ^ n)⁻¹,
          (Subgroup.mem_normalizer_iff.1 (hxnN n) a).1 ha, n, by group⟩
    exact Subgroup.finiteIndex_of_finite_quotient
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz0 : ν z = 0 := congrArg Multiplicative.toAdd (hz : f z = 1)
      show (z : G) ∈ A
      rw [hν z, hz0, zpow_zero, mul_one]
      exact hα z
    · intro hy
      refine ⟨⟨y, y, hy, 0, by simp⟩, ?_, rfl⟩
      exact congrArg Multiplicative.ofAdd (huniq (hα _) hy (m := ν _) (n := 0)
        ((hν ⟨y, y, hy, 0, by simp⟩).symm.trans (by simp)))

end Action

end Hyperbolic.Covering
