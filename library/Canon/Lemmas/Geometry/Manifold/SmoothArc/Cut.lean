import Canon.Lemmas.Geometry.Manifold.SmoothArc.EdgeStar
import Canon.Lemmas.Geometry.Manifold.SmoothArc.Join
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Cutting a curve with finitely many stars into edges and loops

A compact subset of a Hausdorff manifold which has at each of its points a star of smooth arcs is
cut by finitely many points into open edges. A cut point at which the subset is a smooth curve may
be left out: the two edges which meet there are joined to one, or the edge which has both its ends
there is closed to a loop.

## Main definitions

* `Manifold.IsCutBy`: a finite set cuts a set into finitely many open edges and loops.

## Main results

* `Manifold.exists_isCutBy`: the cut by finitely many points.
* `Manifold.IsCutBy.sdiff`: superfluous cut points are left out.
-/

open Set Topology Filter
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold

variable (I) in
/-- The set `D` is an open edge with ends in `Q`: the image of the open unit interval under a curve
which is regular on the closed interval, injective on the open one and has both ends in `Q`. -/
def IsOpenEdge (Q D : Set M) : Prop :=
  ∃ e : ℝ → M, (∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt I e (Icc 0 1) t) ∧ InjOn e (Ioo 0 1) ∧
    (∀ b : Bool, e (if b then 1 else 0) ∈ Q) ∧ e '' Ioo 0 1 = D

variable (I) in
/-- The set `D` is a regular loop: the image of a regular curve of period one which is injective on
a period. -/
def IsRegularLoop (D : Set M) : Prop :=
  ∃ l : ℝ → M, Function.Periodic l 1 ∧ (∀ t, IsRegularCurveAt I l univ t) ∧ InjOn l (Ico 0 1) ∧
    range l = D

variable (I) in
/-- The finite set `Q` cuts the set `S` into finitely many open edges with ends in `Q` and regular
loops. -/
def IsCutBy (S Q : Set M) : Prop :=
  Q.Finite ∧ Q ⊆ S ∧ ∃ 𝒟 : Set (Set M), 𝒟.Finite ∧ 𝒟.PairwiseDisjoint id ∧ ⋃₀ 𝒟 = S \ Q ∧
    ∀ D ∈ 𝒟, IsOpenEdge I Q D ∨ IsRegularLoop I D

variable {S Q V : Set M} {p : M}

/-- An edge run from either of its ends. -/
theorem exists_edge_from {e : ℝ → M} (he : ∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt I e (Icc 0 1) t)
    (hi : InjOn e (Ioo 0 1)) (b : Bool) :
    ∃ α : ℝ → M, (∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt I α (Icc 0 1) t) ∧ InjOn α (Ioo 0 1) ∧
      α 0 = e (if b then 1 else 0) ∧ α 1 = e (if !b then 1 else 0) ∧
      α '' Ioo 0 1 = e '' Ioo 0 1 := by
  cases b
  · exact ⟨e, he, hi, by simp, by simp, rfl⟩
  · refine ⟨fun t => e (-1 * t + 1), fun t ht => (he _ ⟨by linarith [ht.2],
      by linarith [ht.1]⟩).comp_affine (by norm_num)
        (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩) (uniqueDiffOn_Icc one_pos t ht),
      fun s hs t ht h => ?_, by simp, by simp, ?_⟩
    · have := hi ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩ h
      linarith
    · ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact mem_image_of_mem e ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by ring_nf⟩

omit [TopologicalSpace M] in
/-- Pairwise disjoint sets which fill the complement of `Q` in `S`, some of them joined together
with a point of `Q`. -/
theorem pairwiseDisjoint_insert_and_sUnion {𝒟 𝒜 : Set (Set M)} (hd : 𝒟.PairwiseDisjoint id)
    (hun : ⋃₀ 𝒟 = S \ Q) (hQS : Q ⊆ S) (hp : p ∈ Q) (h𝒜 : 𝒜 ⊆ 𝒟) :
    (insert (insert p (⋃₀ 𝒜)) (𝒟 \ 𝒜)).PairwiseDisjoint id ∧
      ⋃₀ insert (insert p (⋃₀ 𝒜)) (𝒟 \ 𝒜) = S \ (Q \ {p}) := by
  have hpD : ∀ D ∈ 𝒟, p ∉ D := fun D hD hpD =>
    (hun.subset (mem_sUnion_of_mem hpD hD)).2 hp
  constructor
  · refine (hd.subset sdiff_subset).insert fun D hD _ => ?_
    refine disjoint_insert_left.2 ⟨hpD D hD.1, disjoint_sUnion_left.2 fun A hA => ?_⟩
    exact hd (h𝒜 hA) hD.1 fun h => hD.2 (h ▸ hA)
  · have h1 : ⋃₀ 𝒜 ∪ ⋃₀ (𝒟 \ 𝒜) = S \ Q := by
      rw [← sUnion_union, union_sdiff_cancel h𝒜, hun]
    rw [sUnion_insert, insert_union, h1]
    ext x
    by_cases hx : x = p
    · subst hx
      simp [hQS hp]
    · simp [hx]

/-- A regular loop is a closed set. -/
theorem IsRegularLoop.isClosed [T2Space M] {D : Set M} (h : IsRegularLoop I D) : IsClosed D := by
  obtain ⟨l, hl, hr, -, rfl⟩ := h
  refine (hl.compact_of_continuous one_ne_zero (continuous_iff_continuousAt.2 fun t => ?_)).isClosed
  simpa [ContinuousWithinAt, ContinuousAt] using (hr t).1.continuousWithinAt

omit [TopologicalSpace M] in
/-- A map which is injective on the open unit interval and does not take its value at the start
there is injective on the interval with its start. -/
theorem injOn_Ico_of_injOn_Ioo {α : ℝ → M} (hi : InjOn α (Ioo 0 1)) (h0 : α 0 ∉ α '' Ioo 0 1) :
    InjOn α (Ico 0 1) := by
  rw [← Ioo_insert_left one_pos]
  exact (injOn_insert (fun h => lt_irrefl _ h.1)).2 ⟨hi, h0⟩

/-- A set cut by `Q` into edges and a closed rest has a star at each point `p` of `Q`, with one arc
for each end of an edge at `p`. -/
theorem hasStarAt_of_edges [T2Space M] {ι : Type*} [Finite ι] {e : ι → ℝ → M} {L : Set M}
    (he : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt I (e i) (Icc 0 1) t)
    (hei : ∀ i, InjOn (e i) (Ioo 0 1)) (heQ : ∀ i (b : Bool), e i (if b then 1 else 0) ∈ Q)
    (heS : ∀ i, e i '' Ioo 0 1 ⊆ S \ Q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (e i '' Ioo 0 1) (e j '' Ioo 0 1)) (hQ : Q.Finite)
    (hL : IsClosed L) (hLQ : Disjoint L Q) (hcov : S ⊆ Q ∪ L ∪ ⋃ i, e i '' Ioo 0 1) (hp : p ∈ Q)
    (hVQ : V ⊆ Q) :
    HasStarAt I S V p (Nat.card {x : ι × Bool // e x.1 (if x.2 then 1 else 0) = p}) := by
  refine hasStarAt_card_ends (K := (Q \ {p}) ∪ L) he ?_ (fun i hi => (heS i hi).2 hp)
    ((hQ.subset sdiff_subset).isClosed.union hL) ?_ ?_
    (fun i => (heS i).trans (sdiff_subset_sdiff_right hVQ))
  · intro i j s hs t ht hst
    have hs' : e i s ∉ Q := (heS i (mem_image_of_mem _ hs)).2
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
      · rintro rfl
        exact hs' (hst ▸ heQ j false)
      · rintro rfl
        exact hs' (hst ▸ heQ j true)
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, hei i hs ht' hst⟩
    · exact absurd (hst ▸ mem_image_of_mem (e j) ht')
        (Set.disjoint_left.1 (hdisj i j hij) (mem_image_of_mem _ hs))
  · rintro (h | h)
    · exact h.2 rfl
    · exact Set.disjoint_left.1 hLQ h hp
  · intro x hx
    rcases hcov hx with (h | h) | h
    · by_cases hxp : x = p
      · exact Or.inl hxp
      · exact Or.inr (Or.inl (Or.inl ⟨h, hxp⟩))
    · exact Or.inr (Or.inl (Or.inr h))
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
      exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, t, ⟨ht.1.le, ht.2.le⟩, rfl⟩))

/-- A point at which `S` is a smooth curve can be left out of the points which cut `S`. -/
theorem IsCutBy.sdiff_singleton [IsManifold I ∞ M] [T2Space M] (h : IsCutBy I S Q) (hp : p ∈ Q)
    (hc : IsCurveAt I S p (Ioo (-1) 1)) : IsCutBy I S (Q \ {p}) := by
  classical
  obtain ⟨hQf, hQS, 𝒟, hfin, hdisj, hun, hD⟩ := h
  let ι := {D : Set M // D ∈ 𝒟 ∧ IsOpenEdge I Q D}
  have : Finite ι := hfin.subset (fun D hD => hD.1)
  choose e he hei heQ heD using fun i : ι => i.2.2
  have hDS : ∀ D ∈ 𝒟, D ⊆ S \ Q := fun D hD => hun ▸ subset_sUnion_of_mem hD
  have heS : ∀ i, e i '' Ioo 0 1 ⊆ S \ Q := fun i => heD i ▸ hDS _ i.2.1
  have hLcl : IsClosed (⋃₀ {D | D ∈ 𝒟 ∧ IsRegularLoop I D}) := by
    rw [sUnion_eq_biUnion]
    exact (hfin.subset fun D hD => hD.1).isClosed_biUnion fun D hD => hD.2.isClosed
  have hstar : HasStarAt I S ∅ p (Nat.card {x : ι × Bool // e x.1 (if x.2 then 1 else 0) = p}) := by
    refine hasStarAt_of_edges he hei heQ heS (fun i j hij => ?_) hQf hLcl ?_ ?_ hp (empty_subset _)
    · rw [heD, heD]
      exact hdisj i.2.1 j.2.1 fun h => hij (Subtype.ext h)
    · exact disjoint_sUnion_left.2 fun D hD => disjoint_sdiff_left.mono_left (hDS D hD.1)
    · intro x hx
      by_cases hxQ : x ∈ Q
      · exact Or.inl (Or.inl hxQ)
      obtain ⟨D, hD𝒟, hxD⟩ := hun.superset ⟨hx, hxQ⟩
      rcases hD D hD𝒟 with h | h
      · exact Or.inr (mem_iUnion.2 ⟨⟨D, hD𝒟, h⟩, (heD ⟨D, hD𝒟, h⟩).superset hxD⟩)
      · exact Or.inl (Or.inr ⟨D, ⟨hD𝒟, h⟩, hxD⟩)
  have hcard := hstar.unique (IsCurveAt.hasStarAt_two isClosed_empty (by rwa [sdiff_empty]))
  obtain ⟨⟨⟨i, b⟩, hib⟩, ⟨⟨j, c⟩, hjc⟩, hne, huniv⟩ := Nat.card_eq_two_iff.1 hcard
  have hends : ∀ k (d : Bool), e k (if d then 1 else 0) = p →
      (k, d) = (i, b) ∨ (k, d) = (j, c) := by
    intro k d hkd
    have := huniv.superset (mem_univ (⟨(k, d), hkd⟩ :
      {x : ι × Bool // e x.1 (if x.2 then 1 else 0) = p}))
    rcases this with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  have hpe : ∀ k, p ∉ e k '' Ioo 0 1 := fun k hk => (heS k hk).2 hp
  -- the edges without an end at `p` and the loops stay as they are
  have hrest : ∀ 𝒜 : Set (Set M), i.1 ∈ 𝒜 → j.1 ∈ 𝒜 → ∀ D ∈ 𝒟 \ 𝒜,
      IsOpenEdge I (Q \ {p}) D ∨ IsRegularLoop I D := by
    intro 𝒜 hi hj D hD𝒜
    rcases hD D hD𝒜.1 with h | h
    · refine Or.inl ⟨e ⟨D, hD𝒜.1, h⟩, he _, hei _, fun d => ⟨heQ _ d, fun hd => ?_⟩, heD _⟩
      rcases hends _ d hd with h' | h'
      · have : D = i.1 := congrArg (fun x => x.1.1) h'
        exact hD𝒜.2 (this ▸ hi)
      · have : D = j.1 := congrArg (fun x => x.1.1) h'
        exact hD𝒜.2 (this ▸ hj)
    · exact Or.inr h
  suffices hsuff : ∃ 𝒜 ⊆ 𝒟, i.1 ∈ 𝒜 ∧ j.1 ∈ 𝒜 ∧
      (IsOpenEdge I (Q \ {p}) (insert p (⋃₀ 𝒜)) ∨ IsRegularLoop I (insert p (⋃₀ 𝒜))) by
    obtain ⟨𝒜, h𝒜, hi𝒜, hj𝒜, hnew⟩ := hsuff
    obtain ⟨h1, h2⟩ := pairwiseDisjoint_insert_and_sUnion hdisj hun hQS hp h𝒜
    refine ⟨hQf.subset sdiff_subset, sdiff_subset.trans hQS, _, (hfin.subset sdiff_subset).insert _,
      h1, h2, ?_⟩
    rintro D (rfl | hD')
    · exact hnew
    · exact hrest 𝒜 hi𝒜 hj𝒜 D hD'
  by_cases hij : i = j
  · subst hij
    have hbc : b ≠ c := fun h => hne (by subst h; rfl)
    have h01 : e i 0 = p ∧ e i 1 = p := by
      cases b <;> cases c
      · exact absurd rfl hbc
      · exact ⟨by simpa using hib, by simpa using hjc⟩
      · exact ⟨by simpa using hjc, by simpa using hib⟩
      · exact absurd rfl hbc
    have hIco := injOn_Ico_of_injOn_Ioo (hei i) (h01.1.symm ▸ hpe i)
    refine ⟨{i.1}, singleton_subset_iff.2 i.2.1, rfl, rfl, Or.inr ?_⟩
    obtain ⟨l, hl, hlr, hli, hlim⟩ := exists_loop_of_edge (h01.1.symm ▸ hc) (he i) hIco
      (h01.2.trans h01.1.symm) (by
        rintro _ ⟨t, ht, rfl⟩
        rcases eq_or_lt_of_le ht.1 with rfl | h0
        · exact h01.1 ▸ hQS hp
        rcases eq_or_lt_of_le ht.2 with rfl | h1
        · exact h01.2 ▸ hQS hp
        · exact (heS i (mem_image_of_mem _ ⟨h0, h1⟩)).1)
    refine ⟨l, hl, hlr, hli, ?_⟩
    rw [hlim, ← Ioo_insert_left one_pos, image_insert_eq, heD, h01.1, sUnion_singleton]
  · refine ⟨{i.1, j.1}, insert_subset i.2.1 (singleton_subset_iff.2 j.2.1), Or.inl rfl, Or.inr rfl,
      Or.inl ?_⟩
    obtain ⟨α, hα, hαi, hα0, hα1, hαim⟩ := exists_edge_from (he i) (hei i) b
    obtain ⟨β, hβ, hβi, hβ0, hβ1, hβim⟩ := exists_edge_from (he j) (hei j) c
    have hα0' := hα0.trans hib
    have hβ0' := hβ0.trans hjc
    have hIco : ∀ (δ : ℝ → M) (k : ι), δ '' Ioo 0 1 = e k '' Ioo 0 1 → δ 0 = p →
        δ '' Ico 0 1 ⊆ S := fun δ k h1 h2 => by
      rw [← Ioo_insert_left one_pos, image_insert_eq, h1, h2]
      exact insert_subset (hQS hp) ((heS k).trans sdiff_subset)
    obtain ⟨f, hf, hfi, hfim, η, hη, hf0, hf1⟩ := exists_joined_edge hc hα hβ
      (injOn_Ico_of_injOn_Ioo hαi (by rw [hα0', hαim]; exact hpe i))
      (injOn_Ico_of_injOn_Ioo hβi (by rw [hβ0', hβim]; exact hpe j)) hα0' hβ0'
      (hIco α i hαim hα0') (hIco β j hβim hβ0') (by
        rw [hαim, hβim, heD, heD]
        exact hdisj i.2.1 j.2.1 fun h => hij (Subtype.ext h))
    have hf0' : f 0 = α 1 := by simpa using hf0 0 ⟨le_rfl, hη.1.le⟩
    have hf1' : f 1 = β 1 := hf1 1 ⟨by linarith [hη.1], le_rfl⟩
    refine ⟨f, hf, hfi, ?_, ?_⟩
    · have h0 : f 0 ∈ Q \ {p} := by
        rw [hf0', hα1]
        refine ⟨heQ i _, fun h => ?_⟩
        rcases hends i _ h with h' | h'
        · exact absurd (congrArg Prod.snd h') (Bool.not_ne_self b)
        · exact hij (congrArg Prod.fst h')
      have h1 : f 1 ∈ Q \ {p} := by
        rw [hf1', hβ1]
        refine ⟨heQ j _, fun h => ?_⟩
        rcases hends j _ h with h' | h'
        · exact hij (congrArg Prod.fst h').symm
        · exact absurd (congrArg Prod.snd h') (Bool.not_ne_self c)
      rintro (_ | _)
      · simpa using h0
      · simpa using h1
    · rw [hfim, hαim, hβim, heD, heD, sUnion_insert, sUnion_singleton]

/-- A star is made of finitely many smooth arcs whose open arcs are relatively open. -/
theorem HasStarAt.exists_arcs [T2Space M] {x : M} {n : ℕ} (h : HasStarAt I S V x n) (hx : x ∈ S) :
    ∃ 𝒜 : Set (ℝ → M), 𝒜.Finite ∧ (∀ a ∈ 𝒜, IsSmoothArcOn I a (Icc 0 1) ∧ a '' Icc 0 1 ⊆ S ∧
      ∃ O, IsOpen O ∧ S ∩ O = a '' Ioo 0 1) ∧ insert x (⋃ a ∈ 𝒜, a '' Icc 0 1) ∈ 𝓝[S] x := by
  obtain ⟨γ, hγ, hγd, hnhds, hsub⟩ := h
  obtain ⟨U, hU, hxU, hUS⟩ := mem_nhdsWithin.1 hnhds
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcl : ∀ i {a b : ℝ}, 0 ≤ a → b ≤ 1 → IsClosed (γ i '' Icc a b) := fun i a b ha hb =>
    (isCompact_Icc.image_of_continuousOn
      ((hγ i).2.continuousOn.mono (Icc_subset_Icc ha hb))).isClosed
  have hε : ∀ i, ∃ ε ∈ Ioc (0 : ℝ) 1, γ i '' Icc 0 ε ⊆ U := by
    intro i
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hγ i).2.continuousOn 0 h0 (hU.mem_nhds ((hγ i).1 ▸ hxU)))
    refine ⟨min (ε / 2) 1, ⟨lt_min (half_pos hε) one_pos, min_le_right _ _⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    refine hball ⟨?_, ht.1, ht.2.trans (min_le_right _ _)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_left _ _)]
  choose ε hε hεU using hε
  have hne : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ≠ x := fun i t ht h =>
    ht.1.ne' ((hγ i).2.injOn ⟨ht.1.le, ht.2⟩ h0 (h.trans (hγ i).1.symm))
  have hS : ∀ i, γ i '' Icc 0 1 ⊆ S := by
    rintro i _ ⟨t, ht, rfl⟩
    by_cases h : γ i t = x
    · rwa [h]
    · exact (hsub ⟨mem_iUnion.2 ⟨i, t, ht, rfl⟩, h⟩).1
  have him : ∀ i, (fun t => γ i (ε i * t + 0)) '' Icc 0 1 = γ i '' Icc 0 (ε i) := fun i => by
    rw [← image_image (γ i) fun t => ε i * t + 0, image_affine_Icc' (hε i).1]
    simp
  have him' : ∀ i, (fun t => γ i (ε i * t + 0)) '' Ioo 0 1 = γ i '' Ioo 0 (ε i) := fun i => by
    rw [← image_image (γ i) fun t => ε i * t + 0, image_affine_Ioo (hε i).1]
    simp
  refine ⟨range fun i t => γ i (ε i * t + 0), finite_range _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨(hγ i).2.comp_affine (hε i).1.ne' (uniqueDiffOn_Icc one_pos) fun t ht => ?_, ?_, ?_⟩
    · exact ⟨by nlinarith [ht.1, (hε i).1], by nlinarith [ht.1, ht.2, (hε i).1, (hε i).2]⟩
    · rw [him]
      exact (image_mono (Icc_subset_Icc le_rfl (hε i).2)).trans (hS i)
    · rw [him']
      refine ⟨U \ (({x} ∪ ⋃ j, ⋃ (_ : j ≠ i), γ j '' Icc 0 1) ∪ γ i '' Icc (ε i) 1),
        hU.sdiff ((isClosed_singleton.union (isClosed_iUnion_of_finite fun j =>
          isClosed_iUnion_of_finite fun _ => hcl j le_rfl le_rfl)).union
            (hcl i (hε i).1.le le_rfl)), ?_⟩
      ext y
      constructor
      · rintro ⟨hyS, hyU, hy⟩
        simp only [mem_union, mem_singleton_iff, mem_iUnion, not_or, not_exists] at hy
        obtain ⟨⟨hyx, hyj⟩, hyi⟩ := hy
        obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 ((hUS ⟨hyU, hyS⟩).resolve_left hyx)
        by_cases hij : j = i
        · subst hij
          refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ?_⟩, rfl⟩
          · rintro rfl
            exact hyx (hγ j).1
          · by_contra hlt
            exact hyi ⟨t, ⟨not_lt.1 hlt, ht.2⟩, rfl⟩
        · exact absurd ⟨t, ht, rfl⟩ (hyj j hij)
      · rintro ⟨t, ht, rfl⟩
        have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans (hε i).2⟩
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht1.1.le, ht1.2⟩
        refine ⟨hS i ⟨t, htI, rfl⟩, hεU i ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, ?_⟩
        rintro ((h | h) | ⟨t', ht', h⟩)
        · exact hne i t ht1 h
        · obtain ⟨j, hj, t', ht', h⟩ := mem_iUnion₂.1 h
          have : γ i t ∈ γ j '' Icc 0 1 ∩ γ i '' Icc 0 1 := ⟨⟨t', ht', h⟩, t, htI, rfl⟩
          rw [hγd j i hj] at this
          exact hne i t ht1 this
        · have := (hγ i).2.injOn ⟨(hε i).1.le.trans ht'.1, ht'.2⟩ htI h
          linarith [ht'.1, ht.2]
  · refine mem_nhdsWithin.2 ⟨U \ ⋃ i, γ i '' Icc (ε i) 1,
      hU.sdiff (isClosed_iUnion_of_finite fun i => hcl i (hε i).1.le le_rfl),
      ⟨hxU, fun h => ?_⟩, ?_⟩
    · obtain ⟨i, t, ht, h⟩ := mem_iUnion.1 h
      exact hne i t ⟨(hε i).1.trans_le ht.1, ht.2⟩ h
    · rintro y ⟨⟨hyU, hy⟩, hyS⟩
      rcases hUS ⟨hyU, hyS⟩ with h | h
      · exact Or.inl h
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
        refine Or.inr (mem_biUnion (mem_range_self i) ?_)
        rw [him]
        refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
        by_contra hlt
        exact hy (mem_iUnion.2 ⟨i, t, ⟨(not_le.1 hlt).le, ht.2⟩, rfl⟩)

/-- Let `D` be a preconnected subset of `S` which misses `Q`. If `D` meets a relatively open subset
`D'` of `S` which together with `Q` covers a closed set around `D'`, then `D` lies in `D'`. -/
theorem subset_of_isPreconnected_of_nonempty_inter {D D' K O : Set M} (hD : IsPreconnected D)
    (hDS : D ⊆ S \ Q) (hO : IsOpen O) (hD' : S ∩ O = D') (hK : IsClosed K) (hD'K : D' ⊆ K)
    (hKD' : K ⊆ D' ∪ Q) (hne : (D ∩ D').Nonempty) : D ⊆ D' := by
  have h1 : D ⊆ O ∪ Kᶜ := fun y hy => by
    by_cases hyK : y ∈ K
    · have := (hKD' hyK).resolve_right (hDS hy).2
      rw [← hD'] at this
      exact Or.inl this.2
    · exact Or.inr hyK
  have h2 : D ∩ (O ∩ Kᶜ) = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => hy.2.2 (hD'K ?_)
    rw [← hD']
    exact ⟨(hDS hy.1).1, hy.2.1⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hD O Kᶜ hO hK.isOpen_compl h1 h2 with h | h
  · intro y hy
    rw [← hD']
    exact ⟨(hDS hy).1, h hy⟩
  · obtain ⟨y, hy, hy'⟩ := hne
    exact absurd (hD'K hy') (h hy)

/-- A compact set with a star at each of its points is cut, by a finite set which may be taken to
contain a given one, into finitely many open edges, and is a smooth curve through each of its points
outside the finite set. -/
theorem exists_isCutBy [T2Space M] (hS : IsCompact S) (hst : ∀ x ∈ S, ∃ n, HasStarAt I S V x n)
    {W : Set M} (hW : W.Finite) (hWS : W ⊆ S) :
    ∃ Q, W ⊆ Q ∧ IsCutBy I S Q ∧ ∀ x ∈ S \ Q, IsCurveAt I S x (Ioo (-1) 1) := by
  have h1 : ∀ x ∈ S, ∃ 𝒜 : Set (ℝ → M), 𝒜.Finite ∧ (∀ a ∈ 𝒜, IsSmoothArcOn I a (Icc 0 1) ∧
      a '' Icc 0 1 ⊆ S ∧ ∃ O, IsOpen O ∧ S ∩ O = a '' Ioo 0 1) ∧
      insert x (⋃ a ∈ 𝒜, a '' Icc 0 1) ∈ 𝓝[S] x := fun x hx => by
    obtain ⟨n, hn⟩ := hst x hx
    exact hn.exists_arcs hx
  choose! 𝒜 h𝒜fin h𝒜 h𝒜n using h1
  obtain ⟨T, hTS, hcov⟩ := hS.elim_nhdsWithin_subcover _ h𝒜n
  -- the arcs, and the points which cut them
  set ℬ : Set (ℝ → M) := ⋃ x ∈ T, 𝒜 x with hℬ
  have hℬfin : ℬ.Finite := T.finite_toSet.biUnion fun x hx => h𝒜fin x (hTS x hx)
  have hℬ' : ∀ a ∈ ℬ, IsSmoothArcOn I a (Icc 0 1) ∧ a '' Icc 0 1 ⊆ S ∧
      ∃ O, IsOpen O ∧ S ∩ O = a '' Ioo 0 1 := fun a ha => by
    obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 ha
    exact h𝒜 x (hTS x hx) a hax
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set Q : Set M := W ∪ T ∪ ((fun a : ℝ → M => a 0) '' ℬ ∪ (fun a : ℝ → M => a 1) '' ℬ) with hQ
  have hQfin : Q.Finite :=
    (hW.union T.finite_toSet).union ((hℬfin.image _).union (hℬfin.image _))
  have hQS : Q ⊆ S := by
    refine union_subset (union_subset hWS hTS) (union_subset ?_ ?_)
    · rintro _ ⟨a, ha, rfl⟩
      exact (hℬ' a ha).2.1 ⟨0, h0, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact (hℬ' a ha).2.1 ⟨1, h1, rfl⟩
  -- the gaps between the cut points of an arc
  let P : (ℝ → M) → Set ℝ := fun a => {t | t ∈ Icc (0 : ℝ) 1 ∧ a t ∈ Q}
  have hPfin : ∀ a ∈ ℬ, (P a).Finite := fun a ha =>
    Set.Finite.of_finite_image (hQfin.subset (by
      rintro _ ⟨t, ht, rfl⟩
      exact ht.2)) ((hℬ' a ha).1.injOn.mono fun t ht => ht.1)
  let G : (ℝ → M) → Set (ℝ × ℝ) := fun a =>
    {p | p.1 ∈ P a ∧ p.2 ∈ P a ∧ p.1 < p.2 ∧ ∀ t ∈ Ioo p.1 p.2, a t ∉ Q}
  let 𝒟 : Set (Set M) := ⋃ a ∈ ℬ, (fun p : ℝ × ℝ => a '' Ioo p.1 p.2) '' G a
  have hsubI : ∀ a, ∀ p ∈ G a, Icc p.1 p.2 ⊆ Icc (0 : ℝ) 1 := fun a p hp =>
    Icc_subset_Icc hp.1.1.1 hp.2.1.1.2
  have hGS : ∀ a ∈ ℬ, ∀ p ∈ G a, a '' Ioo p.1 p.2 ⊆ S \ Q := by
    rintro a ha p hp _ ⟨t, ht, rfl⟩
    exact ⟨(hℬ' a ha).2.1 ⟨t, hsubI a p hp ⟨ht.1.le, ht.2.le⟩, rfl⟩, hp.2.2.2 t ht⟩
  have hsub : ∀ a ∈ ℬ, ∀ p ∈ G a, ∀ b ∈ ℬ, ∀ q ∈ G b,
      (a '' Ioo p.1 p.2 ∩ b '' Ioo q.1 q.2).Nonempty → a '' Ioo p.1 p.2 ⊆ b '' Ioo q.1 q.2 := by
    intro a ha p hp b hb q hq hne
    obtain ⟨hbarc, hbS, O, hO, hSO⟩ := hℬ' b hb
    have hcl : ∀ {c d : ℝ}, 0 ≤ c → d ≤ 1 → IsClosed (b '' Icc c d) := fun {c d} hc hd =>
      (isCompact_Icc.image_of_continuousOn
        (hbarc.continuousOn.mono (Icc_subset_Icc hc hd))).isClosed
    have hq0 : (0 : ℝ) ≤ q.1 := hq.1.1.1
    have hq1 : q.2 ≤ 1 := hq.2.1.1.2
    have hq2 : q.1 < q.2 := hq.2.2.1
    refine subset_of_isPreconnected_of_nonempty_inter (K := b '' Icc q.1 q.2)
      (O := O \ (b '' Icc 0 q.1 ∪ b '' Icc q.2 1))
      (isPreconnected_Ioo.image _ ((hℬ' a ha).1.continuousOn.mono
        (Ioo_subset_Icc_self.trans (hsubI a p hp)))) (hGS a ha p hp)
      (hO.sdiff ((hcl le_rfl (by linarith)).union (hcl (by linarith) le_rfl))) ?_ (hcl hq0 hq1)
      (image_mono Ioo_subset_Icc_self) ?_ hne
    · rw [← inter_sdiff_assoc, hSO]
      ext y
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hy⟩
        refine ⟨t, ⟨?_, ?_⟩, rfl⟩
        · by_contra hlt
          exact hy (Or.inl ⟨t, ⟨ht.1.le, not_lt.1 hlt⟩, rfl⟩)
        · by_contra hlt
          exact hy (Or.inr ⟨t, ⟨not_lt.1 hlt, ht.2.le⟩, rfl⟩)
      · rintro ⟨t, ht, rfl⟩
        have ht0 : 0 < t := hq0.trans_lt ht.1
        have ht1 : t < 1 := ht.2.trans_le hq1
        refine ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, ?_⟩
        rintro (⟨t', ht', h⟩ | ⟨t', ht', h⟩)
        · have := hbarc.injOn ⟨ht'.1, by linarith [ht'.2]⟩ ⟨ht0.le, ht1.le⟩ h
          linarith [ht'.2, ht.1]
        · have := hbarc.injOn ⟨by linarith [ht'.1], ht'.2⟩ ⟨ht0.le, ht1.le⟩ h
          linarith [ht'.1, ht.2]
    · rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with h | h
      · exact Or.inr (h ▸ hq.1.2)
      rcases eq_or_lt_of_le ht.2 with h' | h'
      · exact Or.inr (h' ▸ hq.2.1.2)
      · exact Or.inl ⟨t, ⟨h, h'⟩, rfl⟩
  have hinner : ∀ x ∈ S \ Q, ∃ a ∈ ℬ, ∃ t ∈ Ioo (0 : ℝ) 1, a t = x := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx.1)
    obtain ⟨a, ha, t, ht, rfl⟩ := mem_iUnion₂.1 (hxy.resolve_left fun h =>
      hx.2 (Or.inl (Or.inr (h ▸ hy))))
    have haℬ : a ∈ ℬ := mem_iUnion₂.2 ⟨y, hy, ha⟩
    refine ⟨a, haℬ, t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · rintro rfl
      exact hx.2 (Or.inr (Or.inl ⟨a, haℬ, rfl⟩))
    · rintro rfl
      exact hx.2 (Or.inr (Or.inr ⟨a, haℬ, rfl⟩))
  refine ⟨Q, subset_union_left.trans subset_union_left, ⟨hQfin, hQS, 𝒟, ?_, ?_, ?_, ?_⟩,
    fun x hx => ?_⟩
  · exact hℬfin.biUnion fun a ha => (((hPfin a ha).prod (hPfin a ha)).subset
      fun p hp => ⟨hp.1, hp.2.1⟩).image _
  · intro D hD D' hD' hne
    obtain ⟨a, ha, p, hp, rfl⟩ := mem_iUnion₂.1 hD
    obtain ⟨b, hb, q, hq, rfl⟩ := mem_iUnion₂.1 hD'
    change Disjoint (a '' Ioo p.1 p.2) (b '' Ioo q.1 q.2)
    by_contra hd
    rw [not_disjoint_iff_nonempty_inter] at hd
    exact hne ((hsub a ha p hp b hb q hq hd).antisymm
      (hsub b hb q hq a ha p hp (inter_comm _ _ ▸ hd)))
  · refine Subset.antisymm (sUnion_subset fun D hD => ?_) fun x hx => ?_
    · obtain ⟨a, ha, p, hp, rfl⟩ := mem_iUnion₂.1 hD
      exact hGS a ha p hp
    · obtain ⟨a, haℬ, t, ht, rfl⟩ := hinner x hx
      have h0P : (0 : ℝ) ∈ P a := ⟨h0, Or.inr (Or.inl ⟨a, haℬ, rfl⟩)⟩
      have h1P : (1 : ℝ) ∈ P a := ⟨h1, Or.inr (Or.inr ⟨a, haℬ, rfl⟩)⟩
      obtain ⟨s, ⟨hs, hst⟩, hsmax⟩ := Set.exists_max_image (P a ∩ Iic t) id
        ((hPfin a haℬ).subset inter_subset_left) ⟨0, h0P, ht.1.le⟩
      obtain ⟨r, ⟨hr, htr⟩, hrmin⟩ := Set.exists_min_image (P a ∩ Ici t) id
        ((hPfin a haℬ).subset inter_subset_left) ⟨1, h1P, ht.2.le⟩
      have hst' : s < t := lt_of_le_of_ne hst (by rintro rfl; exact hx.2 hs.2)
      have htr' : t < r := lt_of_le_of_ne htr (by rintro rfl; exact hx.2 hr.2)
      refine ⟨a '' Ioo s r, mem_iUnion₂.2 ⟨a, haℬ, (s, r), ⟨hs, hr, hst'.trans htr', ?_⟩, rfl⟩,
        t, ⟨hst', htr'⟩, rfl⟩
      intro u hu huQ
      have huP : u ∈ P a := ⟨⟨hs.1.1.trans hu.1.le, hu.2.le.trans hr.1.2⟩, huQ⟩
      rcases le_total u t with h | h
      · exact absurd (hsmax u ⟨huP, h⟩) (not_le.2 hu.1)
      · exact absurd (hrmin u ⟨huP, h⟩) (not_le.2 hu.2)
  · intro D hD
    obtain ⟨a, ha, p, hp, rfl⟩ := mem_iUnion₂.1 hD
    have hpos : 0 < p.2 - p.1 := sub_pos.2 hp.2.2.1
    have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, (p.2 - p.1) * t + p.1 ∈ Icc (0 : ℝ) 1 := fun t ht =>
      hsubI a p hp ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have harc := (hℬ' a ha).1.comp_affine hpos.ne' (uniqueDiffOn_Icc one_pos) hmaps
    refine Or.inl ⟨fun t => a ((p.2 - p.1) * t + p.1), fun t ht => ⟨harc.1 t ht, harc.2.1 t ht⟩,
      harc.injOn.mono Ioo_subset_Icc_self, ?_, ?_⟩
    · rintro (_ | _)
      · simpa using hp.1.2
      · simpa using hp.2.1.2
    · rw [← image_image a fun t => (p.2 - p.1) * t + p.1, image_affine_Ioo hpos]
      simp
  · obtain ⟨a, ha, t, ht, rfl⟩ := hinner x hx
    obtain ⟨harc, haS, O, hO, hSO⟩ := hℬ' a ha
    refine harc.isCurveAt_Ioo hO.isClosed_compl ((image_mono Ioo_subset_Icc_self).trans haS)
      (fun y hy => ?_) (hSO ▸ disjoint_compl_right.mono_left inter_subset_right) ht
    by_cases hyO : y ∈ O
    · exact Or.inl (image_mono Ioo_subset_Icc_self (hSO.subset ⟨hy, hyO⟩))
    · exact Or.inr hyO

/-- Points at which `S` is a smooth curve can be left out of the points which cut `S`. -/
theorem IsCutBy.sdiff [IsManifold I ∞ M] [T2Space M] (h : IsCutBy I S Q) {P : Set M} (hPQ : P ⊆ Q)
    (hc : ∀ p ∈ P, IsCurveAt I S p (Ioo (-1) 1)) : IsCutBy I S (Q \ P) := by
  refine (h.1.subset hPQ).induction_on_subset (motive := fun P' _ => IsCutBy I S (Q \ P')) P
    (by rwa [sdiff_empty]) ?_
  intro p P' hp _ hpP' ih
  have h1 : Q \ insert p P' = (Q \ P') \ {p} := by
    rw [Set.sdiff_sdiff, union_singleton]
  rw [h1]
  exact ih.sdiff_singleton ⟨hPQ hp, hpP'⟩ (hc p hp)

end Manifold
