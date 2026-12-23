/-
Charts at the points of a bifold where three arcs of the singular set meet.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.InstantonFloer.Webs.VertexModel

/-!
# Vertices of the singular set

Where a chart of a bifold has a local group of order two the singular set is an arc.  So at a point
where three arcs of the singular set meet the local group is the Klein four-group, and the point is
the centre of the chart.

## Main results

* `GaugeAnalysis.StrongMarking.exists_vertex_of_arcs`: the chart at such a point.
-/

noncomputable section

namespace GaugeAnalysis.StrongMarking

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel InstantonWeb.VertexModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}

/-- A sign change other than the identity is a half turn. -/
theorem eq_halfTurnAt {T : Finset (Fin 3)} {s : Fin 3 → ℤˣ} (hs : s ∈ signGroup T) (h1 : s ≠ 1) :
    ∃ k, s = halfTurnAt k ∧ ∀ l, l ≠ k → l ∈ T := by
  obtain h | ⟨k, rfl⟩ := mem_signGroup_cases
    (s := s) ⟨fun k hk => absurd (Finset.mem_univ k) hk, hs.2⟩
  · exact absurd h h1
  · refine ⟨k, rfl, fun l hl => ?_⟩
    by_contra hn
    have := hs.1 l hn
    simp [halfTurnAt, hl] at this

/-- A point that is not free lies on an axis of the local group. -/
theorem exists_axis {T : Finset (Fin 3)} {x : Coord 3} (h : ¬ IsFree T x) :
    ∃ k, (∀ l, l ≠ k → x l = 0) ∧ ∀ l, l ≠ k → l ∈ T := by
  simp only [IsFree, not_forall] at h
  obtain ⟨s, hs, hx, h1⟩ := h
  obtain ⟨k, rfl, hk⟩ := eq_halfTurnAt hs h1
  refine ⟨k, fun l hl => ?_, hk⟩
  have := congrArg (fun y : Coord 3 => y l) hx
  simp [halfTurnAt, hl] at this
  linarith

/-- **A point where three arcs of the singular set meet is the centre of a chart** whose local
group is the Klein four-group. -/
theorem exists_vertex_of_arcs (A : BifoldAtlas 3 I M S) {p : M} {a : Fin 3 → ℝ → M}
    (ha : ∀ j, ContinuousOn (a j) (Icc 0 1)) (h0 : ∀ j, a j 0 = p)
    (hS : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a j t ∈ S)
    (hinj : ∀ j j', j ≠ j' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, a j t = a j' t' → t = 0) :
    ∃ i, A.axes i = Finset.univ ∧ (0 : Coord 3) ∈ A.domain i ∧ A.chart i 0 = p := by
  obtain ⟨i, x, hx, hxp⟩ := A.exists_chart p
  have hsing : ¬ IsFree (A.axes i) x :=
    (A.chart_mem_iff i x hx).1 (hxp ▸ h0 0 ▸ hS 0 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨k, hk, hkT⟩ := exists_axis hsing
  by_cases hc : x k = 0 ∧ k ∈ A.axes i
  · have hx0 : x = 0 := coord_ext fun l => by
      by_cases hl : l = k
      · rw [hl]; exact hc.1
      · exact hk l hl
    refine ⟨i, Finset.eq_univ_iff_forall.2 fun l => ?_, hx0 ▸ hx, hx0 ▸ hxp⟩
    by_cases hl : l = k
    · rw [hl]; exact hc.2
    · exact hkT l hl
  exfalso
  -- near `x` the points that are not free lie on the axis `k`, and the chart is injective there
  obtain ⟨ρ, hρ, hball, hline, hone⟩ : ∃ ρ > 0, ball x ρ ⊆ A.domain i ∧
      (∀ y ∈ ball x ρ, ¬ IsFree (A.axes i) y → ∀ l, l ≠ k → y l = 0) ∧
      ∀ y ∈ ball x ρ, ∀ z ∈ ball x ρ, A.chart i y = A.chart i z → y k = z k := by
    obtain ⟨ρ₀, hρ₀, hsub⟩ := Metric.isOpen_iff.1 (A.isOpen_domain i) x hx
    by_cases hxk : x k = 0
    · have hkn : k ∉ A.axes i := fun h => hc ⟨hxk, h⟩
      refine ⟨ρ₀, hρ₀, hsub, fun y _ hf => ?_, fun y hy z hz he => ?_⟩
      · obtain ⟨k', hy0, hT⟩ := exists_axis hf
        have : k = k' := by_contra fun hne => hkn (hT k hne)
        exact this ▸ hy0
      · obtain ⟨s, hs, rfl⟩ := (A.chart_eq_iff i y (hsub hy) z (hsub hz)).1 he
        simp [hs.1 k hkn]
    · have hpos : 0 < |x k| := abs_pos.2 hxk
      have hnear : ∀ y ∈ ball x (min ρ₀ |x k|), |y k - x k| < |x k| := fun y hy =>
        (((PiLp.norm_apply_le (y - x) k).trans_lt (mem_ball_iff_norm.1 hy)).trans_le
          (min_le_right _ _))
      have hsub' : ball x (min ρ₀ |x k|) ⊆ A.domain i :=
        (ball_subset_ball (min_le_left _ _)).trans hsub
      refine ⟨min ρ₀ |x k|, lt_min hρ₀ hpos, hsub', fun y hy hf => ?_, fun y hy z hz he => ?_⟩
      · obtain ⟨k', hy0, -⟩ := exists_axis hf
        have : k = k' := by_contra fun hne => by
          have := hnear y hy
          rw [hy0 k hne, zero_sub, abs_neg] at this
          exact lt_irrefl _ this
        exact this ▸ hy0
      · obtain ⟨s, hs, rfl⟩ := (A.chart_eq_iff i y (hsub' hy) z (hsub' hz)).1 he
        rcases Int.units_eq_one_or (s k) with h | h
        · simp [h]
        · exfalso
          have h1 := hnear y hy
          have h2 := hnear _ hz
          simp only [signAct_apply, h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
            neg_mul, one_mul] at h2
          rw [abs_lt] at h1 h2
          rcases abs_cases (x k) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h1 h2 <;> linarith
  -- the arcs read in the coordinate `k`
  obtain ⟨η, hη, hη1, hmem⟩ : ∃ η > 0, η ≤ 1 ∧
      ∀ j, ∀ t ∈ Icc 0 η, a j t ∈ A.chart i '' ball x ρ := by
    have hO : A.chart i '' ball x ρ ∈ 𝓝 p :=
      hxp ▸ (A.isOpen_image i _ isOpen_ball hball).mem_nhds (mem_image_of_mem _ (mem_ball_self hρ))
    have h : ∀ j, ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) 1, t < η → a j t ∈ A.chart i '' ball x ρ := fun j => by
      have := (ha j) 0 ⟨le_rfl, zero_le_one⟩ |>.preimage_mem_nhdsWithin (h0 j ▸ hO)
      obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 this
      exact ⟨η, hη, fun t ht htη => hsub ⟨by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact htη, ht⟩⟩
    choose η hη hsub using h
    set ζ := min (min (η 0) (η 1)) (min (η 2) 2)
    have hζ : 0 < ζ := lt_min (lt_min (hη 0) (hη 1)) (lt_min (hη 2) two_pos)
    have hle : ∀ j, ζ ≤ η j := fun j => by
      fin_cases j
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ζ ≤ 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨ζ / 2, half_pos hζ, by linarith, fun j t ht =>
      hsub j t ⟨ht.1, ht.2.trans (by linarith)⟩ (by linarith [ht.2, hle j])⟩
  choose! y hy hya using hmem
  have hI : ∀ {t}, t ∈ Icc 0 η → t ∈ Icc (0 : ℝ) 1 := fun ht => ⟨ht.1, ht.2.trans hη1⟩
  have haxis : ∀ j, ∀ t ∈ Icc 0 η, ∀ l, l ≠ k → y j t l = 0 := fun j t ht =>
    hline _ (hy j t ht) ((A.chart_mem_iff i _ (hball (hy j t ht))).1
      (hya j t ht ▸ hS j t (hI ht)))
  have heq : ∀ j, ∀ t ∈ Icc 0 η, ∀ j', ∀ t' ∈ Icc 0 η, y j t k = y j' t' k → a j t = a j' t' := by
    intro j t ht j' t' ht' h
    rw [← hya j t ht, ← hya j' t' ht']
    congr 1
    exact coord_ext fun l => by
      by_cases hl : l = k
      · rw [hl, h]
      · rw [haxis j t ht l hl, haxis j' t' ht' l hl]
  have hcont : ∀ j, ContinuousOn (fun t => y j t k) (Icc 0 η) := by
    intro j t ht
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hW : IsOpen (ball x ρ ∩ {z : Coord 3 | |z k - y j t k| < ε}) :=
      isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)
    have hnhds : A.chart i '' (ball x ρ ∩ {z : Coord 3 | |z k - y j t k| < ε}) ∈ 𝓝 (a j t) :=
      (A.isOpen_image i _ hW (inter_subset_left.trans hball)).mem_nhds
        ⟨y j t, ⟨hy j t ht, by simpa using hε⟩, hya j t ht⟩
    filter_upwards [((ha j) t (hI ht)).mono (fun t ht => hI ht) |>.preimage_mem_nhdsWithin hnhds,
      self_mem_nhdsWithin] with t' ht' hmem'
    obtain ⟨z, ⟨hz, hzε⟩, he⟩ := ht'
    rw [Real.dist_eq, hone _ (hy j t' hmem') z hz ((hya j t' hmem').trans he.symm)]
    exact hzε
  have hzero : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη.le⟩
  have hend : η ∈ Icc 0 η := ⟨hη.le, le_rfl⟩
  have hstart : ∀ j, y j 0 k = x k := fun j =>
    hone _ (hy j 0 hzero) x (mem_ball_self hρ) ((hya j 0 hzero).trans ((h0 j).trans hxp.symm))
  -- two of the arcs leave on the same side, so they meet
  have key : ∀ j j', j ≠ j' → y j η k ∈ uIcc (x k) (y j' η k) → False := fun j j' hne h => by
    rw [← hstart j'] at h
    obtain ⟨t, ht, he⟩ := intermediate_value_uIcc (f := fun t => y j' t k) (a := 0) (b := η)
      (by rw [uIcc_of_le hη.le]; exact hcont j') h
    rw [uIcc_of_le hη.le] at ht
    exact hη.ne' (hinj j j' hne η (hI hend) t (hI ht) (heq j η hend j' t ht he.symm))
  obtain ⟨j, j', hne, hs⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin 3 => decide (x k ≤ y j η k)) (by simp)
  rw [decide_eq_decide] at hs
  rcases le_total (y j η k) (y j' η k) with h | h
  · by_cases hle : x k ≤ y j η k
    · exact key j j' hne (mem_uIcc.2 (Or.inl ⟨hle, h⟩))
    · exact key j' j hne.symm (mem_uIcc.2 (Or.inr ⟨h, (not_le.1 fun h' => hle (hs.2 h')).le⟩))
  · by_cases hle : x k ≤ y j' η k
    · exact key j' j hne.symm (mem_uIcc.2 (Or.inl ⟨hle, h⟩))
    · exact key j j' hne (mem_uIcc.2 (Or.inr ⟨h, (not_le.1 fun h' => hle (hs.1 h')).le⟩))

end GaugeAnalysis.StrongMarking

end
