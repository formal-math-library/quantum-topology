/-
Every bifold has an atlas whose charts have convex domains.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.JointAtlas

/-!
# Bifold atlases with convex chart domains

On a small ball around a point of a chart, the only sign changes that return a point of the ball to
the ball are those that fix the centre.  So the charts of an atlas restrict to balls, and every
bifold has an atlas whose charts have convex domains.

## Main results

* `InstantonWeb.BifoldAtlas.exists_isRestriction_convex`: charts with convex domains which are
  restrictions of the charts of an atlas.
-/

open scoped Manifold ContDiff
open Set Filter Metric

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {T : Finset (Fin n)} {x y : Coord n} {s : Fin n → ℤˣ} {r : ℝ}

open scoped Classical in
/-- The axes in `T` whose coordinates vanish at `x`. -/
def vanishingAxes (T : Finset (Fin n)) (x : Coord n) : Finset (Fin n) :=
  T.filter fun k => x k = 0

/-- A sign change fixes a point exactly if it is trivial where the coordinates do not vanish. -/
theorem signAct_eq_self_iff : signAct s x = x ↔ ∀ k, x k ≠ 0 → s k = 1 := by
  refine ⟨fun h k hk => Units.ext (Int.cast_injective (α := ℝ) ?_), fun h => ?_⟩
  · have h1 : ((s k : ℤ) : ℝ) * x k = x k := congrArg (fun v : Coord n => v k) h
    simpa using mul_right_cancel₀ hk (h1.trans (one_mul _).symm)
  · ext k
    show ((s k : ℤ) : ℝ) * x k = x k
    by_cases hk : x k = 0
    · rw [hk, mul_zero]
    · rw [h k hk, Units.val_one, Int.cast_one, one_mul]

/-- The stabiliser of a point. -/
theorem mem_signGroup_vanishingAxes_iff :
    s ∈ signGroup (vanishingAxes T x) ↔ s ∈ signGroup T ∧ signAct s x = x := by
  rw [signAct_eq_self_iff]
  constructor
  · exact fun h => ⟨⟨fun k hk => h.1 k fun h1 => hk (Finset.mem_filter.1 h1).1, h.2⟩,
      fun k hk => h.1 k fun h1 => hk (Finset.mem_filter.1 h1).2⟩
  · refine fun h => ⟨fun k hk => ?_, h.1.2⟩
    by_cases h1 : k ∈ T
    · exact h.2 k fun h2 => hk (Finset.mem_filter.2 ⟨h1, h2⟩)
    · exact h.1.1 k h1

/-- A sign change that returns a point of a small ball to the ball fixes the centre. -/
theorem signAct_eq_self_of_mem_ball (hr : ∀ k, x k ≠ 0 → r ≤ |x k|) (hy : y ∈ ball x r)
    (hs : signAct s y ∈ ball x r) : signAct s x = x := by
  refine signAct_eq_self_iff.2 fun k hk => (Int.units_eq_one_or (s k)).resolve_right fun h => ?_
  have h1 : |y k - x k| < r := (PiLp.norm_apply_le (y - x) k).trans_lt (mem_ball_iff_norm.1 hy)
  have h2 : |((s k : ℤ) : ℝ) * y k - x k| < r :=
    (PiLp.norm_apply_le (signAct s y - x) k).trans_lt (mem_ball_iff_norm.1 hs)
  have h3 := hr k hk
  rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h2
  rw [abs_lt] at h1 h2
  rcases abs_cases (x k) with h4 | h4 <;> linarith

/-- Sign changes that fix the centre of a ball preserve it. -/
theorem mapsTo_signAct_ball (hs : signAct s x = x) : MapsTo (signAct s) (ball x r) (ball x r) := by
  intro y hy
  have h1 : ‖signAct s y - x‖ = ‖y - x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => ?_)
    have h2 : ((s k : ℤ) : ℝ) * x k = x k := congrArg (fun v : Coord n => v k) hs
    show ‖((s k : ℤ) : ℝ) * y k - x k‖ ^ 2 = ‖y k - x k‖ ^ 2
    rw [← h2, ← mul_sub, h2, norm_mul]
    rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]
  rw [mem_ball_iff_norm, h1]
  exact mem_ball_iff_norm.1 hy

/-- The free points of a small ball. -/
theorem isFree_vanishingAxes_iff (hr : ∀ k, x k ≠ 0 → r ≤ |x k|) (hy : y ∈ ball x r) :
    IsFree (vanishingAxes T x) y ↔ IsFree T y := by
  refine ⟨fun h s hs he => h s (mem_signGroup_vanishingAxes_iff.2 ⟨hs, ?_⟩) he,
    fun h s hs he => h s (mem_signGroup_vanishingAxes_iff.1 hs).1 he⟩
  exact signAct_eq_self_of_mem_ball hr hy (by rwa [he])

/-- Around every point of an open set there is a small ball. -/
theorem exists_small_ball {U : Set (Coord n)} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ r, 0 < r ∧ ball x r ⊆ U ∧ ∀ k, x k ≠ 0 → r ≤ |x k| := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t ∧ t ≤ r ∧ ∀ k, x k ≠ 0 → t ≤ |x k| := by
    refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ?_)
    refine (eventually_le_nhds hr).and (eventually_all.2 fun k => ?_)
    by_cases hk : x k = 0
    · exact Eventually.of_forall fun _ h => absurd hk h
    · exact (eventually_le_nhds (abs_pos.2 hk)).mono fun _ h _ => h
  obtain ⟨t, h0, htr, ht⟩ := h1.exists
  exact ⟨t, h0, (ball_subset_ball htr).trans hrU, ht⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}

/-- **Every bifold has an atlas whose charts have convex domains**: the restrictions of the charts
of any atlas to small balls. -/
theorem BifoldAtlas.exists_isRestriction_convex (A : BifoldAtlas n I M S) :
    ∃ (B : BifoldAtlas n I M S) (f : B.Index → A.Index), B.IsRestriction A f ∧
      ∀ j, Convex ℝ (B.domain j) := by
  choose r h0 hU hr using fun (i : A.Index) (x : A.domain i) =>
    exists_small_ball (A.isOpen_domain i) x.2
  have hfix : ∀ (j : Σ i, A.domain i) {s : Fin n → ℤˣ} {y : Coord n},
      y ∈ ball j.2.1 (r j.1 j.2) → signAct s y ∈ ball j.2.1 (r j.1 j.2) →
        signAct s j.2.1 = j.2.1 := fun j _ _ => signAct_eq_self_of_mem_ball (hr j.1 j.2)
  have hfree : ∀ (j : Σ i, A.domain i) {y : Coord n}, y ∈ ball j.2.1 (r j.1 j.2) →
      (IsFree (vanishingAxes (A.axes j.1) j.2.1) y ↔ IsFree (A.axes j.1) y) := fun j _ =>
    isFree_vanishingAxes_iff (hr j.1 j.2)
  refine ⟨{
    Index := Σ i, A.domain i
    axes := fun j => vanishingAxes (A.axes j.1) j.2.1
    card_axes := fun j => (Finset.card_filter_le _ _).trans (A.card_axes j.1)
    domain := fun j => ball j.2.1 (r j.1 j.2)
    isOpen_domain := fun j => isOpen_ball
    stable_domain := fun j s hs =>
      mapsTo_signAct_ball (mem_signGroup_vanishingAxes_iff.1 hs).2
    chart := fun j => A.chart j.1
    continuousOn_chart := fun j => (A.continuousOn_chart j.1).mono (hU _ _)
    isOpen_image := fun j V hV hVd => A.isOpen_image j.1 V hV (hVd.trans (hU _ _))
    chart_eq_iff := fun j y hy z hz => (A.chart_eq_iff j.1 y (hU _ _ hy) z (hU _ _ hz)).trans
      ⟨fun ⟨s, hs, he⟩ => ⟨s, mem_signGroup_vanishingAxes_iff.2
        ⟨hs, hfix j hy (he ▸ hz)⟩, he⟩,
        fun ⟨s, hs, he⟩ => ⟨s, (mem_signGroup_vanishingAxes_iff.1 hs).1, he⟩⟩
    chart_mem_iff := fun j y hy => (A.chart_mem_iff j.1 y (hU _ _ hy)).trans
      (not_congr (hfree j hy).symm)
    exists_chart := fun p => ?_
    contMDiffAt_chart := fun j y hy hf => A.contMDiffAt_chart j.1 y (hU _ _ hy) ((hfree j hy).1 hf)
    bijective_mfderiv := fun j y hy hf =>
      A.bijective_mfderiv j.1 y (hU _ _ hy) ((hfree j hy).1 hf)
    exists_lift := fun i j y hy z hz he => ?_ }, Sigma.fst, fun j => ⟨hU _ _, fun _ _ => rfl⟩,
    fun j => convex_ball _ _⟩
  · obtain ⟨i, x, hx, h⟩ := A.exists_chart p
    exact ⟨⟨i, x, hx⟩, x, mem_ball_self (h0 _ _), h⟩
  · obtain ⟨U, ψ, hUo, hyU, hUd, hψy, hm, hψ, hl⟩ :=
      A.exists_lift i.1 j.1 y (hU _ _ hy) z (hU _ _ hz) he
    refine ⟨(U ∩ ψ ⁻¹' ball j.2.1 (r j.1 j.2)) ∩ ball i.2.1 (r i.1 i.2), ψ,
      (hψ.continuousOn.isOpen_inter_preimage hUo isOpen_ball).inter isOpen_ball,
      ⟨⟨hyU, ?_⟩, hy⟩, inter_subset_right, hψy, fun t ht => ht.1.2,
      hψ.mono (inter_subset_left.trans inter_subset_left), fun t ht => hl t ht.1.1⟩
    rwa [mem_preimage, hψy]

end InstantonWeb
