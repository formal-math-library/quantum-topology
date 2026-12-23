/-
Pairs over the circles of a complex.
-/
import Canon.Lemmas.FurtherTheory.LineFieldParity.Changes
import Canon.Lemmas.HandleCalculus.LineField.GraphParity
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Pairs over circles

In a complex with two edges at each vertex the components are circles.  Over one of them a
continuous family of pairs has a continuous point exactly when the number of changes along its
edges is even.

## Main definitions and results

* `LineFieldParity.IsCycles`: finite complexes with two edges at each vertex.
* `LineFieldParity.IsCycles.exists_isPointOf_iff`: the criterion.
-/

open Set Topology Geometry

namespace LineFieldParity

variable {Y E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [DecidableEq Y]

/-- The complex `B` is the union of the finitely many edges `G`, two at each vertex. -/
structure IsCycles (B : SimplicialComplex ℝ Y) (G : Finset (Finset Y)) : Prop where
  /-- The edges. -/
  edge : ∀ e ∈ G, e ∈ B.faces ∧ e.card = 2
  /-- They make up the complex. -/
  cover : ∀ s ∈ B.faces, ∃ e ∈ G, s ⊆ e
  /-- Two at each vertex. -/
  degree : ∀ e ∈ G, ∀ v ∈ e, (G.filter (v ∈ ·)).card = 2

variable {B : SimplicialComplex ℝ Y} {G : Finset (Finset Y)} {y : Y}

omit [DecidableEq Y] in
/-- A face that meets a component lies in it. -/
theorem hull_subset_component {s : Finset Y} (hs : s ∈ B.faces) {z : Y}
    (hz : z ∈ convexHull ℝ (s : Set Y)) (hzK : z ∈ connectedComponentIn B.space y) :
    convexHull ℝ (s : Set Y) ⊆ connectedComponentIn B.space y := by
  rw [connectedComponentIn_eq hzK]
  exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn hz
    (B.convexHull_subset_space hs)

/-- Faces that meet have a common vertex. -/
theorem exists_common_vertex {s t : Finset Y} (hs : s ∈ B.faces) (ht : t ∈ B.faces) {z : Y}
    (hzs : z ∈ convexHull ℝ (s : Set Y)) (hzt : z ∈ convexHull ℝ (t : Set Y)) :
    z ∈ convexHull ℝ ((s ∩ t : Finset Y) : Set Y) ∧ ∃ v, v ∈ s ∧ v ∈ t := by
  have h : z ∈ convexHull ℝ ((s ∩ t : Finset Y) : Set Y) := by
    rw [Finset.coe_inter, ← B.convexHull_inter_convexHull hs ht]
    exact ⟨hzs, hzt⟩
  obtain ⟨v, hv⟩ := convexHull_nonempty_iff.1 ⟨z, h⟩
  exact ⟨h, v, Finset.mem_inter.1 hv⟩

variable [TopologicalSpace E] [T2Space E] {Q : Y × ℝ → Sym2 E} {J : Set ℝ} {r : ℝ} {q : Y → E}

open Classical in
/-- **Pairs over a circle.**  Over a component of the complex the pairs have a continuous point
exactly when the number of edges along which the labels change is even. -/
theorem IsCycles.exists_isPointOf_iff (h : IsCycles B G) (hy : y ∈ B.space)
    (hQ : IsPairFamilyOn Q (B.space ×ˢ J)) (hJ : Convex ℝ J) (hr : r ∈ J)
    (hq : ∀ e ∈ G, ∀ v ∈ e, q v ∈ Q (v, r)) :
    (∃ a, IsPointOf Q (connectedComponentIn B.space y ×ˢ J) a) ↔
      ∑ e ∈ G.filter (∀ v ∈ ·, v ∈ connectedComponentIn B.space y), change Q J r q e = 0 := by
  set K := connectedComponentIn B.space y with hK
  set G' := G.filter (∀ v ∈ ·, v ∈ K)
  have hKB : K ⊆ B.space := connectedComponentIn_subset _ _
  have hull : ∀ e ∈ G', convexHull ℝ (e : Set Y) ⊆ K := fun e he => by
    obtain ⟨heG, heK⟩ := Finset.mem_filter.1 he
    obtain ⟨v, hv⟩ := B.nonempty_of_mem_faces (h.edge e heG).1
    exact hull_subset_component (h.edge e heG).1 (subset_convexHull _ _ hv) (heK v hv)
  have hedge : ∀ z ∈ K, ∃ e ∈ G', z ∈ convexHull ℝ (e : Set Y) := fun z hz => by
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.1 (hKB hz)
    obtain ⟨e, he, hse⟩ := h.cover s hs
    have hze := convexHull_mono (Finset.coe_subset.2 hse) hzs
    exact ⟨e, Finset.mem_filter.2 ⟨he, fun v hv => hull_subset_component (h.edge e he).1 hze hz
      (subset_convexHull _ _ hv)⟩, hze⟩
  -- the graph
  let ι := {v // v ∈ G'.biUnion id}
  let κ := {e // e ∈ G'}
  have hends : ∀ k : κ, ∃ v w : ι, v ≠ w ∧ k.1 = {v.1, w.1} := fun k => by
    obtain ⟨v, w, hvw, hk⟩ := Finset.card_eq_two.1 (h.edge k.1 (Finset.mem_filter.1 k.2).1).2
    exact ⟨⟨v, Finset.mem_biUnion.2 ⟨k.1, k.2, by simp [hk]⟩⟩,
      ⟨w, Finset.mem_biUnion.2 ⟨k.1, k.2, by simp [hk]⟩⟩, fun e => hvw (congrArg Subtype.val e), hk⟩
  choose a b hab hk using hends
  have hmem : ∀ (k : κ) (i : ι), i.1 ∈ k.1 ↔ i = a k ∨ i = b k := fun k i => by
    rw [hk k, Finset.mem_insert, Finset.mem_singleton]
    exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm
  have hdeg : ∀ i, (Finset.univ.filter fun k => a k = i).card +
      (Finset.univ.filter fun k => b k = i).card = 2 := fun i => by
    obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.1 i.2
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun k _ h1 h2 =>
      hab k (h1.trans h2.symm)), ← h.degree e (Finset.mem_filter.1 he).1 i.1 hie]
    refine Finset.card_bij (fun k _ => k.1) (fun k hk' => ?_) (fun _ _ _ _ => Subtype.ext)
      fun e' he' => ?_
    · refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 k.2).1, (hmem k i).2 ?_⟩
      simpa [eq_comm] using hk'
    · obtain ⟨he'G, hie'⟩ := Finset.mem_filter.1 he'
      have hK' : e' ∈ G' := Finset.mem_filter.2 ⟨he'G, fun v hv =>
        hull_subset_component (h.edge e' he'G).1 (subset_convexHull _ _ hie')
          ((Finset.mem_filter.1 he).2 _ hie) (subset_convexHull _ _ hv)⟩
      refine ⟨⟨e', hK'⟩, ?_, rfl⟩
      simpa [eq_comm] using (hmem ⟨e', hK'⟩ i).1 hie'
  have hconn : ∀ U : Set ι, U.Nonempty → (∀ k, a k ∈ U ↔ b k ∈ U) → U = univ := by
    intro U ⟨v, hv⟩ hU
    have hUk : ∀ (k : κ) (i : ι), i.1 ∈ k.1 → (i ∈ U ↔ a k ∈ U) := fun k i hi => by
      rcases (hmem k i).1 hi with rfl | rfl
      exacts [Iff.rfl, (hU k).symm]
    by_contra hne
    obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem U).1 hne
    have hcl : ∀ S : Set κ, IsClosed (⋃ k ∈ S, convexHull ℝ (k.1 : Set Y)) := fun S =>
      S.toFinite.isClosed_biUnion fun k _ => (k.1.finite_toSet.isCompact_convexHull ℝ).isClosed
    -- the edges in `U` and the others are disjoint closed sets that cover the component
    have hdis : ∀ {k k' : κ} {z : Y}, z ∈ convexHull ℝ (k.1 : Set Y) →
        z ∈ convexHull ℝ (k'.1 : Set Y) → (a k ∈ U ↔ a k' ∈ U) := fun {k k' z} hz hz' => by
      obtain ⟨-, u, hu, hu'⟩ := exists_common_vertex (h.edge k.1 (Finset.mem_filter.1 k.2).1).1
        (h.edge k'.1 (Finset.mem_filter.1 k'.2).1).1 hz hz'
      have hu'' : u ∈ G'.biUnion id := Finset.mem_biUnion.2 ⟨k.1, k.2, hu⟩
      rw [← hUk k ⟨u, hu''⟩ hu, ← hUk k' ⟨u, hu''⟩ hu']
    have hat : ∀ i : ι, ∃ k : κ, i.1 ∈ k.1 := fun i => by
      obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.1 i.2
      exact ⟨⟨e, he⟩, hie⟩
    obtain ⟨kv, hkv⟩ := hat v
    obtain ⟨kw, hkw⟩ := hat w
    have hsub : ∀ {k : κ} {i : ι}, i.1 ∈ k.1 → i.1 ∈ K := fun {k i} hi =>
      (Finset.mem_filter.1 k.2).2 _ hi
    have hKc : IsPreconnected K := isPreconnected_connectedComponentIn
    have hcov : K ⊆ (⋃ k ∈ {k | a k ∈ U}, convexHull ℝ (k.1 : Set Y)) ∪
        ⋃ k ∈ {k | a k ∉ U}, convexHull ℝ (k.1 : Set Y) := fun z hz => by
      obtain ⟨e, he, hze⟩ := hedge z hz
      by_cases hU' : a ⟨e, he⟩ ∈ U
      exacts [Or.inl (mem_iUnion₂.2 ⟨⟨e, he⟩, hU', hze⟩),
        Or.inr (mem_iUnion₂.2 ⟨⟨e, he⟩, hU', hze⟩)]
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hKc _ _ (hcl _) (hcl _) hcov
      (eq_empty_iff_forall_notMem.2 fun z ⟨_, h1, h2⟩ => by
        obtain ⟨k, hk1, hz1⟩ := mem_iUnion₂.1 h1
        obtain ⟨k', hk2, hz2⟩ := mem_iUnion₂.1 h2
        exact hk2 ((hdis hz1 hz2).1 hk1)) with h1 | h1
    · obtain ⟨k, hkU, hz⟩ := mem_iUnion₂.1 (h1 (hsub hkw))
      exact hw ((hUk kw w hkw).2 ((hdis (subset_convexHull _ _ hkw) hz).2 hkU))
    · obtain ⟨k, hkU, hz⟩ := mem_iUnion₂.1 (h1 (hsub hkv))
      exact hkU ((hdis (subset_convexHull _ _ hkv) hz).1 ((hUk kv v hkv).1 hv))
  obtain ⟨k₀⟩ : Nonempty κ := by
    obtain ⟨e, he, -⟩ := hedge y (mem_connectedComponentIn hy)
    exact ⟨⟨e, he⟩⟩
  have : Nonempty ι := ⟨a k₀⟩
  have hQK := hQ.mono (prod_mono_left (t := J) hKB)
  have hqι : ∀ i : ι, q i.1 ∈ Q (i.1, r) := fun i => by
    obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.1 i.2
    exact hq e (Finset.mem_filter.1 he).1 _ hie
  have hkK : ∀ k : κ, convexHull ℝ ({(a k).1, (b k).1} : Set Y) ⊆ K := fun k => by
    simpa [hk k] using hull k.1 k.2
  rw [← Finset.sum_coe_sort, ← HandleCalculus.LineField.exists_change_iff_sum_eq_zero hconn hdeg]
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨fun i => offset r q F i, fun k => by
      rw [← change_pair hQK hJ hr (hkK k) (hqι _) (hqι _) hF, ← hk k]⟩
  · rintro ⟨f, hf⟩
    -- a point over each edge, with the offsets `f` at its ends
    have hone : ∀ k : κ, ∃ F, IsPointOf Q (convexHull ℝ (k.1 : Set Y) ×ˢ J) F ∧
        ∀ i : ι, i.1 ∈ k.1 → offset r q F i = f i := fun k => by
      have hQk := hQK.mono (prod_mono_left (t := J) (hull k.1 k.2))
      have hak : (a k).1 ∈ convexHull ℝ (k.1 : Set Y) :=
        subset_convexHull _ _ ((hmem k (a k)).2 (Or.inl rfl))
      obtain ⟨x, hx, hxf⟩ : ∃ x ∈ Q ((a k).1, r), (if x = q (a k).1 then (0 : ZMod 2) else 1) =
          f (a k) := by
        obtain ⟨x, hx, hne⟩ := hQk.exists_ne (y := ((a k).1, r)) ⟨hak, hr⟩ (hqι (a k))
        rcases (by decide : ∀ c : ZMod 2, 0 = c ∨ 1 = c) (f (a k)) with h0 | h0
        exacts [⟨_, hqι (a k), by simp [h0]⟩, ⟨x, hx, by simp [hne, h0]⟩]
      obtain ⟨F, hF, hFx⟩ := hQk.exists_isPointOf ((convex_convexHull ℝ _).prod hJ)
        (y := ((a k).1, r)) ⟨hak, hr⟩ hx
      have h1 : offset r q F (a k) = f (a k) := by rw [← hxf, offset, hFx]
      have h2 := change_pair hQk hJ hr (by simp [hk k]) (hqι (a k)) (hqι (b k)) hF
      rw [← hk k, hf k, h1] at h2
      refine ⟨F, hF, fun i hi => ?_⟩
      rcases (hmem k i).1 hi with rfl | rfl
      exacts [h1, (add_left_cancel h2).symm]
    choose F hF hFf using hone
    have hagree : ∀ {k k' : κ} {z : Y}, z ∈ convexHull ℝ (k.1 : Set Y) →
        z ∈ convexHull ℝ (k'.1 : Set Y) → ∀ s ∈ J, F k (z, s) = F k' (z, s) := by
      intro k k' z hz hz' s hs
      obtain ⟨hzc, v, hv, hv'⟩ := exists_common_vertex (h.edge k.1 (Finset.mem_filter.1 k.2).1).1
        (h.edge k'.1 (Finset.mem_filter.1 k'.2).1).1 hz hz'
      let i : ι := ⟨v, Finset.mem_biUnion.2 ⟨k.1, k.2, hv⟩⟩
      have hm : ∀ {l : κ}, v ∈ l.1 → F l (v, r) ∈ Q (v, r) := fun {l} hl =>
        (hF l).2 (v, r) ⟨subset_convexHull _ _ hl, hr⟩
      have hsub : ∀ l : κ, k.1 ∩ k'.1 ⊆ l.1 → IsPointOf Q
          (convexHull ℝ ((k.1 ∩ k'.1 : Finset Y) : Set Y) ×ˢ J) (F l) := fun l hl =>
        (hF l).mono (prod_mono_left (convexHull_mono (Finset.coe_subset.2 hl)))
      exact (hQK.mono (prod_mono_left ((convexHull_mono (Finset.coe_subset.2
        Finset.inter_subset_left)).trans (hull k.1 k.2)))).eqOn
        ((convex_convexHull ℝ _).prod hJ).isPreconnected (hsub k Finset.inter_subset_left)
        (hsub k' Finset.inter_subset_right)
        (y := (v, r)) ⟨subset_convexHull _ _ (Finset.mem_inter.2 ⟨hv, hv'⟩), hr⟩
        (eq_of_offset_eq (hqι i) (hm hv) (hm hv') ((hFf k i hv).trans (hFf k' i hv').symm))
        ⟨hzc, hs⟩
    choose! e he hze using hedge
    let Φ : Y × ℝ → E := fun z => F (if h : z.1 ∈ K then ⟨e z.1, he _ h⟩ else k₀) z
    have heq : ∀ k : κ, EqOn Φ (F k) (convexHull ℝ (k.1 : Set Y) ×ˢ J) := fun k z hz => by
      have hzK := hull k.1 k.2 hz.1
      simp only [Φ, dif_pos hzK]
      exact hagree (hze _ hzK) hz.1 _ hz.2
    have hU : K ×ˢ J = ⋃ k : κ, convexHull ℝ (k.1 : Set Y) ×ˢ J := by
      rw [← iUnion_prod_const]
      congr 1
      exact subset_antisymm (fun z hz => mem_iUnion.2 ⟨⟨e z, he z hz⟩, hze z hz⟩)
        (iUnion_subset fun k => hull k.1 k.2)
    refine ⟨Φ, fun z hz => ?_, fun z hz => ?_⟩
    · rw [hU, ContinuousWithinAt, nhdsWithin_iUnion, Filter.tendsto_iSup]
      intro k
      by_cases hzk : z.1 ∈ convexHull ℝ (k.1 : Set Y)
      · exact ((hF k).1.congr (heq k)) z ⟨hzk, hz.2⟩
      · have hcl : IsClosed (convexHull ℝ (k.1 : Set Y)) :=
          (k.1.finite_toSet.isCompact_convexHull ℝ).isClosed
        rw [notMem_closure_iff_nhdsWithin_eq_bot.1 fun h' => hzk
          (closure_minimal (fun _ h => h.1) (hcl.preimage continuous_fst) h')]
        exact Filter.tendsto_bot
    · rw [heq ⟨e z.1, he _ hz.1⟩ ⟨hze _ hz.1, hz.2⟩]
      exact (hF _).2 z ⟨hze _ hz.1, hz.2⟩

end LineFieldParity
