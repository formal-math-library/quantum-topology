/-
The powers in the graph-like vectors of a lollipop tree with one more loop.
-/
import Canon.Lemmas.Checks.Proofs.LollipopTrunk
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LoopAdded

/-!
# The powers of the graph with one more loop

## Main results

* `FurtherTheorems.GraphLikeBasis.colour_le_sum_stickColour`: in a lollipop tree with one univalent
  vertex the colour there is at most the sum of the colours of the sticks.
* `FurtherTheorems.GraphLikeBasis.IsLoopAdded.relLollipopFactor_snoc`: the powers of `1 - A²` of the
  graph with one more loop.
-/

open scoped Manifold ContDiff
open Set Function Checks.BandedGraph

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- Every vertex of a tree but one has an edge towards this one, and different vertices have
different ones. -/
theorem exists_edge_towards [Nonempty (Fin nE)] (hT : (loopComplement G loop).Connected)
    (u : Fin nV) : ∃ f : Fin nV → Fin nE, InjOn f {u}ᶜ ∧
      ∀ v ≠ u, f v ∉ range loop ∧ ∃ b, G.ends (f v) b = v := by
  set T := loopComplement G loop
  have key : ∀ v ≠ u, ∃ e ∉ range loop, ∃ b, G.ends e b = v ∧
      T.dist (G.ends e !b) u < T.dist v u := by
    intro v hv
    obtain ⟨p, hp⟩ := hT.exists_walk_length_eq_dist v u
    cases p with
    | nil => exact (hv rfl).elim
    | @cons _ w _ hadj q =>
      obtain ⟨⟨e, he, hew⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hadj
      have h1 : T.dist w u < T.dist v u := by
        rw [← hp, SimpleGraph.Walk.length_cons]
        exact Nat.lt_succ_of_le (SimpleGraph.dist_le q)
      rcases Sym2.eq_iff.1 hew with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact ⟨e, he, false, h2, h3 ▸ h1⟩
      · exact ⟨e, he, true, h3, h2 ▸ h1⟩
  choose! f hf b hb hd using key
  refine ⟨f, fun v hv v' hv' hvv => ?_, fun v hv => ⟨hf v hv, b v, hb v hv⟩⟩
  by_contra hne
  have h1 : b v' = !b v := Bool.eq_not_of_ne fun h => hne (by
    rw [← hb v hv, ← hb v' hv', hvv, h])
  have h2 := hd v hv
  have h3 := hd v' hv'
  rw [hvv, ← h1, hb v' hv'] at h2
  rw [← hvv, h1, Bool.not_not, hb v hv] at h3
  exact h2.asymm h3

/-- **The colour at the univalent vertex** of a lollipop tree is at most the sum of the colours of
the sticks. -/
theorem colour_le_sum_stickColour (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (hr : Topology.IsDeformationRetract G.support) (hi : Injective loop)
    (he : ∀ e, G.ends e false = G.ends e true ↔ e ∈ range loop) {h : Fin nE × Bool}
    (hu : ∀ v, (G.halfEdges v).card = 1 ↔ v = G.ends h.1 h.2)
    (hv : ∀ v, (G.halfEdges v).card = 3 ∨ (G.halfEdges v).card = 1) {p : ℕ} {point : Fin nV → ℕ}
    {σ : Fin nE → ℕ} (hσ : σ ∈ WRT.lollipopColourings G loop p point) :
    σ h.1 ≤ ∑ i, WRT.stickColour G loop σ i := by
  classical
  have : Nonempty (Fin nE) := ⟨h.1⟩
  set u := G.ends h.1 h.2 with hudef
  obtain ⟨f, hf, hfe⟩ := exists_edge_towards (isTreeOffLoops hF hr hi he).1.connected u
  set N := Finset.univ.filter fun e => e ∉ range loop with hN
  have hcard : N.card + g = nE := by
    have h1 : N = (Finset.univ.image loop)ᶜ := by
      ext e
      simp [hN]
    have h2 := Finset.card_le_univ (Finset.univ.image loop)
    rw [Finset.card_image_of_injective _ hi, Finset.card_fin, Fintype.card_fin] at h2
    rw [h1, Finset.card_compl, Finset.card_image_of_injective _ hi, Finset.card_fin,
      Fintype.card_fin, Nat.sub_add_cancel h2]
  have himage : (Finset.univ.erase u).image f = N := by
    refine Finset.eq_of_subset_of_card_le (fun e he' => ?_) ?_
    · obtain ⟨v, hv', rfl⟩ := Finset.mem_image.1 he'
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hfe v (Finset.ne_of_mem_erase hv')).1⟩
    · rw [Finset.card_image_of_injOn fun v hv v' hv' h => hf (Finset.ne_of_mem_erase hv)
        (Finset.ne_of_mem_erase hv') h, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin]
      have := card_edges_add_one hF hr
      omega
  set S : Fin nV → ℕ := fun v => ∑ x ∈ (G.halfEdges v).filter (fun x => x.1 ∉ range loop), σ x.1
  set L : Fin nV → ℕ := fun v =>
    ∑ i ∈ Finset.univ.filter (fun i => G.ends (loop i) false = v), WRT.stickColour G loop σ i
  have hS : ∑ v, S v = 2 * ∑ e ∈ N, σ e := by
    have h1 := Finset.sum_fiberwise (Finset.univ.filter fun x : Fin nE × Bool => x.1 ∉ range loop)
      (fun x => G.ends x.1 x.2) fun x => σ x.1
    have h2 : ∀ v, S v = ∑ x ∈ (Finset.univ.filter fun x : Fin nE × Bool =>
        x.1 ∉ range loop) with G.ends x.1 x.2 = v, σ x.1 := fun v => by
      simp only [S, Skein.StripGraph.halfEdges]
      rw [Finset.filter_comm]
    rw [Finset.sum_congr rfl fun v _ => h2 v, h1, hN, Finset.sum_filter, Finset.sum_filter,
      Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [Fintype.sum_bool, two_mul]
  have hL : ∑ v, L v = ∑ i, WRT.stickColour G loop σ i := Finset.sum_fiberwise _ _ _
  have hmem : h ∈ G.halfEdges u := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hSu : σ h.1 ≤ S u := by
    refine Finset.single_le_sum (f := fun x : Fin nE × Bool => σ x.1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.2 ⟨hmem, fun hh => ?_⟩)
    have h1 : ∀ b b', G.ends h.1 b = G.ends h.1 b' := by
      simp [(he _).2 hh]
    have h2 : ∀ b, (h.1, b) ∈ G.halfEdges u := fun b =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 _ _⟩
    simpa using Finset.card_le_one.1 ((hu u).2 rfl).le _ (h2 false) _ (h2 true)
  have key : ∀ v ≠ u, 2 * σ (f v) ≤ S v + L v := fun v hvu => by
    obtain ⟨hfv, b, hb⟩ := hfe v hvu
    have hm : (f v, b) ∈ G.halfEdges v := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
    by_cases hj : ∃ i, G.ends (loop i) false = v
    · obtain ⟨i, rfl⟩ := hj
      have h1 : σ (f (G.ends (loop i) false)) ≤ S (G.ends (loop i) false) :=
        Finset.single_le_sum (f := fun x : Fin nE × Bool => σ x.1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨hm, hfv⟩)
      have h2 : σ (f (G.ends (loop i) false)) ≤ WRT.stickColour G loop σ i :=
        Finset.single_le_sum (f := fun x : Fin nE × Bool => σ x.1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨hm, fun h => hfv ⟨i, h.symm⟩⟩)
      have h3 : WRT.stickColour G loop σ i ≤ L (G.ends (loop i) false) :=
        Finset.single_le_sum (f := WRT.stickColour G loop σ) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)
      omega
    · push Not at hj
      have h3 := (hv v).resolve_right fun h => hvu ((hu v).1 h)
      have h1 : S v = ∑ x ∈ G.halfEdges v, σ x.1 := by
        refine Finset.sum_congr (Finset.filter_true_of_mem fun x hx => ?_) fun _ _ => rfl
        rintro ⟨i, hi'⟩
        have h4 : ∀ b, G.ends x.1 b = G.ends x.1 false := by
          simp [(he x.1).2 ⟨i, hi'⟩]
        exact hj i (by rw [hi', ← h4 x.2, (Finset.mem_filter.1 hx).2])
      obtain ⟨x, y, z, hxy, hxz, hyz, hx⟩ := Finset.card_eq_three.1 h3
      obtain ⟨-, -, -, t1, t2, t3, -, -⟩ :=
        hσ.2.2 v h3 x (by simp [hx]) y (by simp [hx]) z (by simp [hx]) hxy hyz hxz.symm
      rw [h1, hx, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
      rw [hx, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> rw [← h] at t1 t2 t3 ⊢ <;> simp only at t1 t2 t3 ⊢ <;> omega
  have h1 : 2 * ∑ e ∈ N, σ e ≤ ∑ v ∈ Finset.univ.erase u, (S v + L v) := by
    rw [← himage, Finset.sum_image fun v hv v' hv' h => hf (Finset.ne_of_mem_erase hv)
      (Finset.ne_of_mem_erase hv') h, Finset.mul_sum]
    exact Finset.sum_le_sum fun v hv => key v (Finset.ne_of_mem_erase hv)
  rw [← hS, Finset.sum_add_distrib, ← Finset.add_sum_erase _ S (Finset.mem_univ u)] at h1
  have h2 := Finset.add_sum_erase _ L (Finset.mem_univ u)
  rw [hL] at h2
  omega

/-- A lollipop tree of any genus with a single univalent vertex has loops. -/
theorem IsGraphLikeTree.isLollipopTree_and_pos (hG : IsGraphLikeTree G loop) {h : Fin nE × Bool}
    (hu : ∀ v, (G.halfEdges v).card = 1 ↔ v = G.ends h.1 h.2) :
    WRT.IsLollipopTree G loop ∧ 0 < g := by
  have key : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)) →
      Topology.IsDeformationRetract G.support →
      (∀ v, (G.halfEdges v).card = 3 ∨ (G.halfEdges v).card = 1) → 0 < g := fun hF hr hv => by
    have h1 := sum_card_halfEdges G
    have h2 := card_edges_add_one hF hr
    have h3 := Finset.add_sum_erase _ (fun v => (G.halfEdges v).card)
      (Finset.mem_univ (G.ends h.1 h.2))
    rw [Finset.sum_congr rfl fun v hv' => (hv v).resolve_right fun h' =>
      Finset.ne_of_mem_erase hv' ((hu v).1 h'), Finset.sum_const, (hu _).2 rfl, h1,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, smul_eq_mul] at h3
    omega
  rcases hG with hG | ⟨rfl, hF, hr, ⟨-, rfl⟩ | hv⟩
  · refine ⟨hG, ?_⟩
    rcases hG.2.2.2.2.1 with ⟨rfl, -⟩ | ⟨-, hv⟩
    · exact one_pos
    · exact key hG.1 hG.2.1 hv
  · exact h.1.elim0
  · exact (key hF hr hv).false.elim

namespace IsLoopAdded

variable {F' : Type*} [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  {G' : Skein.StripGraph F' nV (nE + 1)} {h : Fin nE × Bool} (hl : IsLoopAdded G h G')
include hl

/-- The edge at the only univalent vertex is a trunk. -/
theorem isTrunk (he : ∀ i, G.ends (loop i) false = G.ends (loop i) true) :
    WRT.IsTrunk G loop h.1 := by
  have h1 : ∀ e b, G.ends e b = G.ends h.1 h.2 ↔ (e, b) = h := fun e b => by
    have : (e, b) ∈ G.halfEdges (G.ends h.1 h.2) ↔ (e, b) = h := by
      rw [hl.halfEdges_old, Finset.mem_singleton]
    simpa [Skein.StripGraph.halfEdges] using this
  refine ⟨{G.ends h.1 h.2}ᶜ, fun e => ?_, hl.ends_loop_ne he, fun v hv hv' =>
    hv' ((hl.card_eq_one_iff v).1 hv)⟩
  rw [mem_compl_singleton_iff, mem_compl_singleton_iff, ne_eq, ne_eq, h1, h1]
  rcases h with ⟨e', _ | _⟩ <;> simp

/-- **The powers of the new graph**: the colour of the trunk now counts twice. -/
theorem relLollipopFactor_snoc (hG : WRT.IsLollipopTree G loop) (hg : 0 < g) (A : ℂˣ) {p c : ℕ}
    {σ : Fin nE → ℕ} (hσ : σ ∈ WRT.lollipopColourings G loop p fun _ => 2 * c) (a : ℕ) :
    WRT.relLollipopFactor G' (addLoop loop) A (Fin.snoc (α := fun _ => ℕ) σ a) =
      ((1 - (A : ℂ) ^ 2)⁻¹) ^ c * WRT.relLollipopFactor G loop A σ := by
  classical
  have hv1 := (hl.card_eq_one_iff _).2 rfl
  have he : ∀ i, G.ends (loop i) false = G.ends (loop i) true := fun i =>
    (hG.2.2.2.1 _).2 ⟨i, rfl⟩
  have hc : σ h.1 = 2 * c := hσ.2.1 _ hv1 h (by simp [hl.halfEdges_old])
  have h0 : WRT.trunkHalf G' (addLoop loop) (Fin.snoc (α := fun _ => ℕ) σ a) = 0 := by
    refine if_neg ?_
    rintro ⟨v, hv⟩
    rcases (hl.isClosedLollipopShape hG.2.2 hg).2.2 with ⟨h1, -⟩ | ⟨-, h1⟩
    · omega
    · rw [h1 v] at hv
      omega
  have h1 : WRT.trunkHalf G loop σ = c := by
    have h2 : Finset.univ.filter (WRT.IsTrunk G loop) = {h.1} := by
      ext e
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h2 => (existsUnique_isTrunk hG ⟨_, hv1⟩).unique h2.2 (hl.isTrunk he),
        fun h2 => ⟨Finset.mem_univ _, h2 ▸ hl.isTrunk he⟩⟩
    have h3 : ∑ e ∈ Finset.univ.filter (WRT.IsTrunk G loop), σ e = 2 * c := by
      rw [h2, Finset.sum_singleton, hc]
    rw [WRT.trunkHalf, if_pos ⟨_, hv1⟩]
    convert Nat.mul_div_cancel_left c two_pos
  have h2 : c ≤ ∑ i, WRT.stickColour G loop σ i / 2 := by
    have hV : ¬(g = 1 ∧ nV = 1 ∧ nE = 1) := by
      rintro ⟨-, rfl, -⟩
      exact hl.ends_loop_ne he ⟨0, hg⟩ (Subsingleton.elim _ _)
    have h3 := colour_le_sum_stickColour hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.1 hl.card_eq_one_iff
      (hG.2.2.2.2.1.resolve_left hV).2 hσ
    have h4 : ∑ i, WRT.stickColour G loop σ i = 2 * ∑ i, WRT.stickColour G loop σ i / 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨c', hc', -⟩ := hσ.1 i
      omega
    omega
  have h3 : ∀ i : Fin g, WRT.stickColour G' (addLoop loop) (Fin.snoc (α := fun _ => ℕ) σ a)
      i.castSucc = WRT.stickColour G loop σ i := fun i => by simp [hl.stickColour_castSucc he]
  rw [WRT.relLollipopFactor, WRT.relLollipopFactor, h0, h1, ← pow_add, Fin.sum_univ_castSucc]
  congr 1
  simp only [h3, hl.stickColour_last, Fin.snoc_castSucc, hc]
  omega

end IsLoopAdded

end FurtherTheorems.GraphLikeBasis
