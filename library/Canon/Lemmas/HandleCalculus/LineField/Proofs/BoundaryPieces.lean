/-
Subdividing a finite graph subordinate to an open cover.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Pieces of a graph

A finite complex of dimension at most one is a union of closed sets, one in each member of a
given open cover, any two of which meet in finitely many points only.

## Main results

* `HandleCalculus.LineField.exists_graph_pieces`: the closed sets.
-/

noncomputable section

open Set Metric Filter Topology Geometry AffineMap

namespace HandleCalculus.LineField

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*}

/-- A finite graph subordinate to an open cover: closed pieces with finite intersections. -/
theorem exists_graph_pieces (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hcard : ∀ t ∈ K.faces, t.card ≤ 2) {Ω : ι → Set V} (hΩ : ∀ i, IsOpen (Ω i))
    (hcov : K.space ⊆ ⋃ i, Ω i) :
    ∃ (P : ι → Set V) (Q : Finset V), (∀ i, IsClosed (P i) ∧ P i ⊆ K.space ∩ Ω i) ∧
      K.space ⊆ ⋃ i, P i ∧ ∀ i j, i ≠ j → P i ∩ P j ⊆ Q := by
  classical
  have hpair : ∀ t ∈ K.faces, ∃ a b : V, t = {a, b} := fun t ht => by
    have h0 : t.Nonempty := K.nonempty_of_mem_faces ht
    rcases Nat.lt_or_eq_of_le (hcard t ht) with h | h
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 h) h0.card_pos)
      exact ⟨a, a, by simp⟩
    · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h
      exact ⟨a, b, rfl⟩
  choose! a b hab using hpair
  have hcompact : IsCompact K.space :=
    hK.isCompact_biUnion fun t _ => t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hcompact hΩ hcov
  have hfin : ∃ M : ℝ, ∀ t ∈ K.faces, ‖b t - a t‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hK.image fun t => ‖b t - a t‖).bddAbove
    exact ⟨M, fun t ht => hM ⟨t, ht, rfl⟩⟩
  obtain ⟨M, hM⟩ := hfin
  obtain ⟨n, hn⟩ := exists_nat_gt (max (M / δ) 0)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hMn : M < δ * n := by
    have := (le_max_left (M / δ) 0).trans_lt hn
    rwa [div_lt_iff₀ hδ, mul_comm] at this
  -- the pieces
  let piece : Finset V → ℕ → Set V := fun t k =>
    lineMap (a t) (b t) '' Icc ((k : ℝ) / n) ((k + 1) / n)
  let I : Set (Finset V × ℕ) := K.faces ×ˢ Iio n
  have hI : I.Finite := hK.prod (finite_Iio n)
  have hparam : ∀ k < n, ∀ u ∈ Icc ((k : ℝ) / n) ((k + 1) / n), u ∈ Icc (0 : ℝ) 1 :=
    fun k hk u hu => ⟨le_trans (by positivity) hu.1, hu.2.trans <| (div_le_one hn0).2 <| by
      exact_mod_cast hk⟩
  have hhull : ∀ t ∈ K.faces, convexHull ℝ (t : Set V) = lineMap (a t) (b t) '' Icc (0 : ℝ) 1 :=
    fun t ht => by
      rw [show (t : Set V) = {a t, b t} by conv_lhs => rw [hab t ht]; simp, convexHull_pair,
        segment_eq_image_lineMap]
  have hsub : ∀ p ∈ I, piece p.1 p.2 ⊆ convexHull ℝ (p.1 : Set V) := by
    rintro ⟨t, k⟩ ⟨ht, hk⟩
    rw [hhull t ht]
    exact image_mono (hparam k hk)
  have hchart : ∀ p ∈ I, ∃ i, piece p.1 p.2 ⊆ Ω i := by
    rintro ⟨t, k⟩ ⟨ht, hk⟩
    have hx : lineMap (a t) (b t) ((k : ℝ) / n) ∈ K.space :=
      K.convexHull_subset_space ht (hsub (t, k) ⟨ht, hk⟩ ⟨_, left_mem_Icc.2
        (div_le_div_of_nonneg_right (by linarith) hn0.le), rfl⟩)
    obtain ⟨i, hi⟩ := hleb _ hx
    refine ⟨i, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    refine hi (mem_ball.2 ?_)
    rw [dist_lineMap_lineMap, dist_comm (a t), dist_eq_norm (b t), Real.dist_eq]
    calc |u - (k : ℝ) / n| * ‖b t - a t‖ ≤ 1 / n * ‖b t - a t‖ :=
          mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [hu.1, show (0 : ℝ) < 1 / n by positivity],
            by linarith [hu.2, show ((k : ℝ) + 1) / n = k / n + 1 / n from add_div _ _ _]⟩)
              (norm_nonneg _)
      _ ≤ 1 / n * M := mul_le_mul_of_nonneg_left (hM t ht) (by positivity)
      _ < δ := by rw [one_div_mul_eq_div, div_lt_iff₀ hn0]; exact hMn
  have : Nonempty ι ∨ K.faces = ∅ := by
    rcases K.faces.eq_empty_or_nonempty with h | ⟨t, ht⟩
    · exact .inr h
    · obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces ht
      obtain ⟨i, -⟩ := mem_iUnion.1 (hcov (K.convexHull_subset_space ht
        (subset_convexHull ℝ _ hx)))
      exact .inl ⟨i⟩
  rcases this with hne | hempty
  swap
  · exact ⟨fun _ => ∅, ∅, fun i => ⟨isClosed_empty, empty_subset _⟩,
      by simp [SimplicialComplex.space, hempty], fun i j _ => by simp⟩
  choose! col hcol using hchart
  let Q : Finset V := hK.toFinset.biUnion fun t =>
    (Finset.range (n + 1)).image fun m : ℕ => lineMap (a t) (b t) ((m : ℝ) / n)
  have hQmem : ∀ t ∈ K.faces, ∀ m ≤ n, lineMap (a t) (b t) ((m : ℝ) / n) ∈ Q := fun t ht m hm =>
    Finset.mem_biUnion.2 ⟨t, hK.mem_toFinset.2 ht,
      Finset.mem_image.2 ⟨m, Finset.mem_range.2 (Nat.lt_succ_of_le hm), rfl⟩⟩
  have hends : ∀ t ∈ K.faces, a t ∈ Q ∧ b t ∈ Q := fun t ht =>
    ⟨by simpa using hQmem t ht 0 n.zero_le,
      by simpa [div_self hn0.ne'] using hQmem t ht n le_rfl⟩
  have hone : ∀ p ∈ I, ∀ p' ∈ I, p ≠ p' → piece p.1 p.2 ∩ piece p'.1 p'.2 ⊆ Q := by
    rintro ⟨t, k⟩ hp ⟨t', k'⟩ hp' hne x ⟨hx, hx'⟩
    obtain ⟨ht, hk⟩ := hp
    obtain ⟨ht', hk'⟩ := hp'
    by_cases htt : t = t'
    · subst htt
      rcases eq_or_ne (a t) (b t) with he | he
      · obtain ⟨u, -, rfl⟩ := hx
        simpa [he] using (hends t ht).2
      · obtain ⟨u, hu, rfl⟩ := hx
        obtain ⟨u', hu', e⟩ := hx'
        obtain rfl := lineMap_injective ℝ he e
        rcases Nat.lt_or_gt_of_ne (fun h => hne (by rw [h]) : k ≠ k') with h | h
        · have h' : ((k : ℝ) + 1) / n ≤ k' / n :=
            div_le_div_of_nonneg_right (by exact_mod_cast h) hn0.le
          rw [show u' = ((k' : ℕ) : ℝ) / n by linarith [hu.2, hu'.1]]
          exact hQmem t ht k' (le_of_lt hk')
        · have h' : ((k' : ℝ) + 1) / n ≤ k / n :=
            div_le_div_of_nonneg_right (by exact_mod_cast h) hn0.le
          rw [show u' = ((k : ℕ) : ℝ) / n by linarith [hu.1, hu'.2]]
          exact hQmem t ht k (le_of_lt hk)
    · have hmem := K.inter_subset_convexHull ht ht' ⟨hsub (t, k) ⟨ht, hk⟩ hx,
        hsub (t', k') ⟨ht', hk'⟩ hx'⟩
      rw [← Finset.coe_inter] at hmem
      have hle : (t ∩ t').card ≤ 1 := by
        by_contra hgt
        have e : ∀ {s : Finset V}, s ∈ K.faces → t ∩ t' ⊆ s → t ∩ t' = s := fun hs hsub' =>
          Finset.eq_of_subset_of_card_le hsub' (by linarith [hcard _ hs])
        exact htt ((e ht Finset.inter_subset_left).symm.trans (e ht' Finset.inter_subset_right))
      obtain ⟨z, hz⟩ : (t ∩ t').Nonempty := by
        by_contra h
        simp [Finset.not_nonempty_iff_eq_empty.1 h] at hmem
      have hsingle : t ∩ t' = {z} := Finset.eq_singleton_iff_unique_mem.2
        ⟨hz, fun w hw => Finset.card_le_one.1 hle w hw z hz⟩
      rw [hsingle, Finset.coe_singleton, convexHull_singleton] at hmem
      obtain rfl : x = z := hmem
      have hxt := (Finset.mem_inter.1 hz).1
      rw [hab t ht] at hxt
      rcases Finset.mem_insert.1 hxt with rfl | h
      · exact (hends t ht).1
      · exact Finset.mem_singleton.1 h ▸ (hends t ht).2
  refine ⟨fun i => ⋃ p ∈ {p ∈ I | col p = i}, piece p.1 p.2, Q, fun i => ⟨?_, ?_⟩, fun x hx => ?_,
    fun i j hij x hx => ?_⟩
  · exact (hI.subset fun _ h => h.1).isClosed_biUnion fun p _ =>
      (isCompact_Icc.image lineMap_continuous).isClosed
  · exact iUnion₂_subset fun p hp => subset_inter
      ((hsub p hp.1).trans (K.convexHull_subset_space hp.1.1)) (hp.2 ▸ hcol p hp.1)
  · obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    rw [hhull t ht] at hxt
    obtain ⟨u, hu, rfl⟩ := hxt
    obtain ⟨k, hk, hku⟩ : ∃ k < n, u ∈ Icc ((k : ℝ) / n) ((k + 1) / n) := by
      have hn' : 0 < n := by exact_mod_cast hn0
      have hun : 0 ≤ u * n := mul_nonneg hu.1 hn0.le
      rcases hu.2.lt_or_eq with h | rfl
      · refine ⟨⌊u * n⌋₊, (Nat.floor_lt hun).2 (by nlinarith), ?_, ?_⟩
        · rw [div_le_iff₀ hn0]; exact Nat.floor_le hun
        · rw [le_div_iff₀ hn0]; exact (Nat.lt_floor_add_one _).le
      · refine ⟨n - 1, by omega, ?_⟩
        rw [Nat.cast_sub hn', Nat.cast_one, sub_add_cancel, div_self hn0.ne']
        exact ⟨(div_le_one hn0).2 (by linarith), le_rfl⟩
    exact mem_iUnion.2 ⟨col (t, k), mem_iUnion₂.2 ⟨(t, k), ⟨⟨ht, hk⟩, rfl⟩, u, hku, rfl⟩⟩
  · obtain ⟨⟨p, hp, hxp⟩, ⟨p', hp', hxp'⟩⟩ :=
      And.intro (mem_iUnion₂.1 hx.1) (mem_iUnion₂.1 hx.2)
    exact hone p hp.1 p' hp'.1 (fun e => hij (hp.2.symm.trans (e ▸ hp'.2))) ⟨hxp, hxp'⟩

end HandleCalculus.LineField

end
