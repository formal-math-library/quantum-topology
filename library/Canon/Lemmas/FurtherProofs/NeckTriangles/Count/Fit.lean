/-
The outer and inner tuples of a long neck cover compact sets.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ThetaSets
import Canon.Lemmas.SymmetricProduct.Count

/-!
# Outer and inner tuples cover compact sets

Let a compact set of pairs of a tuple and a point of another space be given, such that a tuple with
a point at the centre is in an open set and has no other point in the coordinate disc, and the
second part is then off a closed set.  For short parameters every tuple of the set is an outer one,
or an inner one with a second part off the closed set.

## Main results

* `FurtherProofs.NeckTriangles.innerTuples_mem_nhds`: the inner tuples near a crossing tuple.
* `FurtherProofs.NeckTriangles.eventually_outer_or_inner`: compact sets.
-/

open Set Metric Topology Filter SymmetricProductSpace

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {c₀ : BoundaryCoordinates X 1} {d : ℕ}
  {O : Set (SymmetricProductSpace X d)} {x : SymmetricProductSpace X d}

/-- A tuple of `O` through the centre, with no other point in the coordinate disc, has a
neighbourhood of inner tuples. -/
theorem innerTuples_mem_nhds [T2Space X] (ht : (c₀.coord 0).target = ball 0 4) (hO : IsOpen O)
    (hx : x ∈ O) (hc : c₀.point 0 ∈ points x) (hn : (points x).Nodup)
    (hout : ∀ a ∈ points x, a ∈ (c₀.coord 0).source → a = c₀.point 0) :
    innerTuples c₀ O ∈ 𝓝 x := by
  classical
  set U : Set X := {a | a ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 a‖ < 1} with hU
  set W : Set X := ((c₀.coord 0).symm '' closedBall 0 1)ᶜ with hW
  have hUo : IsOpen U := by
    convert (c₀.coord 0).isOpen_inter_preimage (isOpen_ball : IsOpen (ball (0 : ℂ) 1)) using 1
    ext a
    simp [hU]
  have hWo : IsOpen W := (isClosed_disc ht (by norm_num)).isOpen_compl
  have hUW : Disjoint U W := disjoint_left.2 fun a ha hw =>
    (notMem_disc_iff ht (by norm_num)).1 hw ha.1 |>.not_gt ha.2
  have hcU : c₀.point 0 ∈ U := ⟨c₀.point_mem 0, by simp [c₀.coord_point 0]⟩
  have hmem : ∀ a ∈ points x, a ∈ U ∪ W := fun a ha => by
    by_cases hs : a ∈ (c₀.coord 0).source
    · exact Or.inl (hout a ha hs ▸ hcU)
    · exact Or.inr ((notMem_disc_iff ht (by norm_num)).2 fun h => absurd h hs)
  have hiff : ∀ a ∈ points x, (a ∈ U ↔ c₀.point 0 = a) := fun a ha =>
    ⟨fun h => (hout a ha h.1).symm, fun h => h ▸ hcU⟩
  have hcount : (points x).countP (· ∈ U) = 1 := by
    rw [Multiset.countP_congr rfl fun a ha => propext (hiff a ha)]
    exact Multiset.count_eq_one_of_mem hn hc
  have hcol : ContinuousOn (collapseDisc c₀ 1) (U ∪ W) := by
    refine ContinuousOn.union_of_isOpen ?_ ?_ hUo hWo
    · exact continuousOn_const.congr fun a ha => if_pos ha
    · exact continuousOn_id.congr fun a ha => if_neg fun h => disjoint_left.1 hUW h ha
  have hfix : SymmetricProductSpace.map (collapseDisc c₀ 1) x = x := by
    refine SymmetricProductSpace.ext ?_
    rw [points_map]
    refine (Multiset.map_congr rfl fun a ha => ?_).trans (Multiset.map_id _)
    rw [collapseDisc]
    split_ifs with h
    exacts [(hiff a ha).1 h, rfl]
  filter_upwards [eventually_countP_eq hUo hWo hUW hmem,
    ((continuousOn_map (hUo.union hWo) hcol).continuousAt ((isOpen_setOf_forall_mem
      (hUo.union hWo)).mem_nhds hmem)).preimage_mem_nhds (hO.mem_nhds (hfix.symm ▸ hx))]
    with y hy hyO
  exact ⟨(Multiset.countP_congr rfl fun _ _ => rfl).trans (hy.trans hcount), hyO⟩

/-- A tuple without a point at the centre is an outer one. -/
theorem exists_mem_outerTuples (ht : (c₀.coord 0).target = ball 0 4) (hc : c₀.point 0 ∉ points x) :
    ∃ r ∈ Ioo (0 : ℝ) 1, x ∈ outerTuples c₀ r := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ {a | a ∈ points x},
      a ∉ (c₀.coord 0).symm '' closedBall 0 (2 * r) := by
    refine (eventually_all_finite (Multiset.finite_toSet _)).2 fun a ha => ?_
    by_cases hs : a ∈ (c₀.coord 0).source
    · have hne : 0 < ‖c₀.coord 0 a‖ := norm_pos_iff.2 fun h => hc <| by
        rwa [← (c₀.coord 0).injOn hs (c₀.point_mem 0) (h.trans (c₀.coord_point 0).symm)]
      filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (half_pos hne))] with r hr
      have := hr.2.trans_le (min_le_left _ _)
      have := hr.2.trans_le (min_le_right _ _)
      exact (notMem_disc_iff ht (by linarith)).2 fun _ => by linarith
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      exact (notMem_disc_iff ht (by linarith [hr.2])).2 fun h => absurd h hs
  obtain ⟨r, hr, hr'⟩ := (h.and (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨r, hr', hr⟩

/-- **Outer and inner tuples cover compact sets** of pairs of a tuple and a point of another space,
for short parameters. -/
theorem eventually_outer_or_inner [T2Space X] (ht : (c₀.coord 0).target = ball 0 4)
    (hO : IsOpen O) {E : Type*} [TopologicalSpace E] {N : Set E} (hN : IsClosed N)
    {R : Set (SymmetricProductSpace X d × E)} (hR : IsCompact R)
    (h : ∀ p ∈ R, c₀.point 0 ∈ points p.1 → (p.1 ∈ O ∧ (points p.1).Nodup ∧
      ∀ a ∈ points p.1, a ∈ (c₀.coord 0).source → a = c₀.point 0) ∧ p.2 ∉ N) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ R,
      p.1 ∈ outerTuples c₀ (t ^ 5) ∨ p.1 ∈ innerTuples c₀ O ∧ p.2 ∉ N := by
  refine eventually_nhdsWithin_of_eventually_nhds
    (hR.eventually_forall_of_forall_eventually fun p hp => ?_)
  by_cases hc : c₀.point 0 ∈ points p.1
  · obtain ⟨⟨hpO, hn, hout⟩, hpN⟩ := h p hp hc
    have h₁ : ∀ᶠ q in 𝓝 p, q.1 ∈ innerTuples c₀ O ∧ q.2 ∉ N :=
      (continuous_fst.continuousAt.eventually (innerTuples_mem_nhds ht hO hpO hc hn hout)).and
        (continuous_snd.continuousAt.eventually (hN.isOpen_compl.mem_nhds hpN))
    exact (continuous_snd.continuousAt.eventually h₁).mono fun q hq => Or.inr hq
  · obtain ⟨r, hr, hpr⟩ := exists_mem_outerTuples ht hc
    have h₁ : ∀ᶠ q in 𝓝 p, q.1 ∈ outerTuples c₀ r :=
      continuous_fst.continuousAt.eventually ((isOpen_outerTuples ht (by linarith [hr.2])).mem_nhds
        hpr)
    have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 5 < r :=
      (continuous_pow 5).continuousAt.eventually_lt continuousAt_const (by simpa using hr.1)
    filter_upwards [continuous_snd.continuousAt.eventually h₁,
      continuous_fst.continuousAt.eventually h₂] with q hq hqr
    exact Or.inl fun a ha hmem => hq a ha
      (image_mono (closedBall_subset_closedBall (by linarith)) hmem)

end FurtherProofs.NeckTriangles

end
