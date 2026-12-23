/-
Minimal sets of a foliation of codimension one.
-/
import Canon.Lemmas.Topology.Pseudogroup.Transversal
import Mathlib.Order.Zorn
import Mathlib.Topology.Separation.Hausdorff

/-!
# Minimal sets of foliations

A minimal set of a foliation is a non-empty union of leaves each of which is dense in it.  On a
compact space the closure of every leaf contains one.

If near each minimal set there is an open set that it meets and all of whose leaves accumulate at
the minimal set, as next to a leaf with contracting holonomy, then there are only finitely many
minimal sets.  They have disjoint neighbourhoods, and open sets that meet all of them meet every
leaf.

## Main results

* `isOpen_setOf_leaf_meets`: the leaves that meet an open set fill an open set.
* `exists_isMinimalSet_subset`: a closed union of leaves contains a minimal set.
* `finite_setOf_isMinimalSet`: there are finitely many minimal sets if each attracts leaves.
* `exists_disjoint_neighbourhoods`: then they have disjoint neighbourhoods.
* `exists_leaf_meets`: open sets that meet all minimal sets meet every leaf.
-/

namespace FurtherProofs.TautFoliation

open Set Filter Topology.Pseudogroup
open scoped Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {F : CodimensionFoliation n 1 M}
  {C K K' U : Set M} {x : M}

/-- The leaves that meet an open set fill an open set. -/
theorem isOpen_setOf_leaf_meets (F : CodimensionFoliation n 1 M) (hU : IsOpen U) :
    IsOpen {x | (leaf F x ∩ U).Nonempty} := by
  set S := {x | (leaf F x ∩ U).Nonempty}
  have hstep : ∀ φ ∈ F.charts, ∀ z ∈ φ.source,
      ∀ᶠ w in 𝓝 z, (φ w).2 = (φ z).2 → (w ∈ interior S) = (z ∈ interior S) := by
    intro φ hφ z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ z) (φ.map_source hz)
    have move : ∀ a b : M, a ∈ φ.source → b ∈ φ.source → φ a ∈ Metric.ball (φ z) r →
        φ b ∈ Metric.ball (φ z) r → (φ b).2 = (φ a).2 → a ∈ interior S → b ∈ interior S := by
      intro a b ha hb hab hbb he hi
      have hmem : ∀ c, φ c ∈ Metric.ball (φ z) r →
          ((φ a).1, (φ c).2) ∈ Metric.ball (φ z) r := fun c hc => by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hab hc ⊢
        exact ⟨hab.1, hc.2⟩
      have hb' : φ.symm ((φ a).1, (φ b).2) ∈ interior S := by
        rw [he]
        exact (φ.left_inv ha).symm ▸ hi
      have hcont : ContinuousAt (fun c => φ.symm ((φ a).1, (φ c).2)) b :=
        ContinuousAt.comp (g := φ.symm) (f := fun c => ((φ a).1, (φ c).2))
          (φ.continuousAt_symm (hball (hmem b hbb)))
          (continuousAt_const.prodMk (φ.continuousAt hb).snd)
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [φ.open_source.mem_nhds hb,
        (φ.continuousAt hb).eventually (Metric.isOpen_ball.mem_nhds hbb),
        hcont.eventually (isOpen_interior.mem_nhds hb')] with c hc hcb hci
      have hl : φ.symm ((φ a).1, (φ c).2) ∈ leaf F c :=
        mem_leaf_of_mem_box hφ hball hc (φ.map_target (hball (hmem c hcb))) hcb
          (by rw [φ.right_inv (hball (hmem c hcb))]; exact hmem c hcb)
          (by rw [φ.right_inv (hball (hmem c hcb))])
      have hc' : φ.symm ((φ a).1, (φ c).2) ∈ S := interior_subset hci
      change (leaf F _ ∩ U).Nonempty at hc'
      rwa [leaf_eq_of_mem hl] at hc'
    filter_upwards [φ.open_source.mem_nhds hz,
      (φ.continuousAt hz).eventually (Metric.ball_mem_nhds _ hr)] with w hw hwb heq
    exact propext ⟨move w z hw hz hwb (Metric.mem_ball_self hr) heq.symm,
      move z w hz hw (Metric.mem_ball_self hr) hwb heq⟩
  refine isOpen_iff_mem_nhds.2 fun x hx => mem_interior_iff_mem_nhds.1 ?_
  obtain ⟨y, hy, hyU⟩ := hx
  have hUS : U ⊆ S := fun u hu => ⟨u, mem_leaf_self F u, hu⟩
  rw [← eq_of_mem_leaf hstep hy]
  exact interior_maximal hUS hU hyU

/-- The closure of a union of leaves is a union of leaves. -/
theorem leaf_subset_closure (hC : ∀ x ∈ C, leaf F x ⊆ C) (hx : x ∈ closure C) :
    leaf F x ⊆ closure C := by
  refine fun y hy => mem_closure_iff.2 fun U hU hyU => ?_
  obtain ⟨z, ⟨w, hw, hwU⟩, hz⟩ :=
    mem_closure_iff.1 hx _ (isOpen_setOf_leaf_meets F hU) ⟨y, hy, hyU⟩
  exact ⟨w, hwU, hC z hz hw⟩

/-- The closure of a leaf contains the closures of all its leaves. -/
theorem closure_leaf_subset {y : M} (hy : y ∈ closure (leaf F x)) :
    closure (leaf F y) ⊆ closure (leaf F x) :=
  closure_minimal (leaf_subset_closure (fun _ hz => (leaf_eq_of_mem hz).subset) hy)
    isClosed_closure

/-- A **minimal set** of the foliation `F`: a non-empty set that is the closure of each leaf
through one of its points. -/
structure IsMinimalSet (F : CodimensionFoliation n 1 M) (K : Set M) : Prop where
  nonempty : K.Nonempty
  closure_leaf : ∀ x ∈ K, closure (leaf F x) = K

namespace IsMinimalSet

/-- A minimal set is closed. -/
theorem isClosed (hK : IsMinimalSet F K) : IsClosed K :=
  hK.nonempty.elim fun x hx => hK.closure_leaf x hx ▸ isClosed_closure

/-- Minimal sets that meet are equal. -/
theorem eq_of_mem (hK : IsMinimalSet F K) (hK' : IsMinimalSet F K') (hx : x ∈ K) (hx' : x ∈ K') :
    K = K' :=
  (hK.closure_leaf x hx).symm.trans (hK'.closure_leaf x hx')

/-- If a leaf accumulates at a point of a minimal set, then at all of them. -/
theorem subset_closure_leaf (hK : IsMinimalSet F K)
    (h : (K ∩ closure (leaf F x)).Nonempty) : K ⊆ closure (leaf F x) :=
  h.elim fun y hy => (hK.closure_leaf y hy.1).symm.subset.trans (closure_leaf_subset hy.2)

end IsMinimalSet

/-- A closed non-empty union of leaves of a compact space contains a minimal set. -/
theorem exists_isMinimalSet_subset [CompactSpace M] (hne : C.Nonempty) (hc : IsClosed C)
    (hC : ∀ x ∈ C, leaf F x ⊆ C) : ∃ K ⊆ C, IsMinimalSet F K := by
  obtain ⟨K, hKC, hK⟩ := zorn_superset_nonempty
    {D : Set M | D.Nonempty ∧ IsClosed D ∧ ∀ x ∈ D, leaf F x ⊆ D} (fun c hc hchain hne => by
      have : Nonempty c := hne.to_subtype
      refine ⟨⋂₀ c, ⟨IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (fun D hD D' hD' => (hchain.total hD hD').elim (fun h => ⟨D, hD, subset_rfl, h⟩)
          fun h => ⟨D', hD', h, subset_rfl⟩)
        (fun D hD => (hc hD).1) (fun D hD => (hc hD).2.1.isCompact)
        fun D hD => (hc hD).2.1, isClosed_sInter fun D hD => (hc hD).2.1, fun x hx =>
        subset_sInter fun D hD => (hc hD).2.2 x (hx D hD)⟩, fun D hD => sInter_subset_of_mem hD⟩)
    C ⟨hne, hc, hC⟩
  refine ⟨K, hKC, hK.prop.1, fun x hx => ?_⟩
  have hle : closure (leaf F x) ⊆ K := closure_minimal (hK.prop.2.2 x hx) hK.prop.2.1
  exact hle.antisymm (hK.le_of_le ⟨⟨x, subset_closure (mem_leaf_self F x)⟩, isClosed_closure,
    fun y hy => leaf_subset_closure (fun z hz => (leaf_eq_of_mem hz).subset) hy⟩ hle)

/-- The closure of every leaf of a compact space contains a minimal set. -/
theorem exists_isMinimalSet_subset_closure [CompactSpace M] (F : CodimensionFoliation n 1 M)
    (x : M) : ∃ K, IsMinimalSet F K ∧ K ⊆ closure (leaf F x) :=
  (exists_isMinimalSet_subset ⟨x, subset_closure (mem_leaf_self F x)⟩ isClosed_closure fun _ hy =>
    leaf_subset_closure (fun _ hz => (leaf_eq_of_mem hz).subset) hy).imp fun _ h => ⟨h.2, h.1⟩

/-- Let each minimal set meet an open set all of whose leaves accumulate at the minimal set.  Then
there are only finitely many minimal sets: the leaves that accumulate at one of them fill an open
set, these open sets cover the space, and each contains one minimal set alone. -/
theorem finite_setOf_isMinimalSet [CompactSpace M]
    (h : ∀ K, IsMinimalSet F K → ∃ U, IsOpen U ∧ (K ∩ U).Nonempty ∧
      ∀ y ∈ U, (K ∩ closure (leaf F y)).Nonempty) : {K | IsMinimalSet F K}.Finite := by
  choose U hU hKU hatt using h
  let O : {K | IsMinimalSet F K} → Set M := fun K => {x | (leaf F x ∩ U K K.2).Nonempty}
  have hO : ∀ (K : {K | IsMinimalSet F K}) (x : M), x ∈ O K → K.1 ⊆ closure (leaf F x) := by
    rintro ⟨K, hK⟩ x ⟨y, hy, hyU⟩
    have := hK.subset_closure_leaf (hatt K hK y hyU)
    rwa [leaf_eq_of_mem hy] at this
  have hcover : univ ⊆ ⋃ K, O K := fun x _ => by
    obtain ⟨K, hK, hKx⟩ := exists_isMinimalSet_subset_closure F x
    obtain ⟨y, hy, hyU⟩ := hKU K hK
    obtain ⟨z, hzU, hz⟩ := mem_closure_iff.1 (hKx hy) _ (hU K hK) hyU
    exact mem_iUnion.2 ⟨⟨K, hK⟩, z, hz, hzU⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O
    (fun K => isOpen_setOf_leaf_meets F (hU K K.2)) hcover
  refine (t.finite_toSet.image Subtype.val).subset fun K' hK' => ?_
  obtain ⟨x, hx⟩ := IsMinimalSet.nonempty hK'
  obtain ⟨K, hKt, hxK⟩ : ∃ K ∈ t, x ∈ O K := by simpa using ht (mem_univ x)
  obtain ⟨y, hy⟩ := K.2.nonempty
  have hy' : y ∈ K' := IsMinimalSet.closure_leaf hK' x hx ▸ hO K x hxK hy
  exact ⟨K, hKt, K.2.eq_of_mem hK' hy hy'⟩

/-- Finitely many minimal sets of a compact Hausdorff space have disjoint open neighbourhoods. -/
theorem exists_disjoint_neighbourhoods [CompactSpace M] [T2Space M]
    (h : {K | IsMinimalSet F K}.Finite) :
    ∃ V : Set M → Set M, (∀ K, IsMinimalSet F K → IsOpen (V K) ∧ K ⊆ V K) ∧
      {K | IsMinimalSet F K}.PairwiseDisjoint V := by
  have hd : {K | IsMinimalSet F K}.PairwiseDisjoint fun K => 𝓝ˢ K := fun K hK K' hK' hne =>
    separatedNhds_iff_disjoint.1 <| .of_isCompact_isCompact (IsMinimalSet.isClosed hK).isCompact
      (IsMinimalSet.isClosed hK').isCompact <| disjoint_left.2 fun _ hx hx' =>
        hne (IsMinimalSet.eq_of_mem hK hK' hx hx')
  obtain ⟨V, hV, hVd⟩ := hd.exists_mem_filter_basis h fun K => hasBasis_nhdsSet K
  exact ⟨V, fun K _ => hV K, hVd⟩

/-- Open sets that meet all minimal sets of a compact space meet every leaf. -/
theorem exists_leaf_meets [CompactSpace M] {U : Set M → Set M}
    (hU : ∀ K, IsMinimalSet F K → IsOpen (U K) ∧ (K ∩ U K).Nonempty) (x : M) :
    ∃ K, IsMinimalSet F K ∧ (leaf F x ∩ U K).Nonempty := by
  obtain ⟨K, hK, hKx⟩ := exists_isMinimalSet_subset_closure F x
  obtain ⟨hO, y, hy, hyU⟩ := hU K hK
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff.1 (hKx hy) _ hO hyU
  exact ⟨K, hK, z, hz, hzU⟩

end FurtherProofs.TautFoliation
