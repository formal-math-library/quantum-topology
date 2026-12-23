/-
Lifts of paths to local geodesics from a point.
-/
import Canon.Lemmas.Geometry.CATZero.LocalToGlobal
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Lifting paths to local geodesics

In a proper space in which every point has a ball with the midpoint inequality, a Lipschitz path
of ends lifts uniquely to a path of local geodesics from a fixed point, once the first one is
given. The lifts extend a little by continuation and to the limit since the bound on the motion
of the ends is a bound on the motion of the whole local geodesic.

## Main definitions

* `Metric.IsGeodesicLift p a K Γ I`: `Γ u` runs from `p` to `a u` for `u` in `I` and moves with
  speed at most `K`.

## Main results

* `Metric.exists_isLocalGeodesicOn_of_tendsto`: uniform limits of local geodesics.
* `Metric.exists_isGeodesicLift`: lifts exist.
* `Metric.IsGeodesicLift.eq`: lifts are unique.
-/

open Set Filter
open scoped Topology

namespace Metric

variable {X : Type*} [MetricSpace X]

/-- The curves `Γ u`, for `u` in `I`, are local geodesics from `p` to `a u` and move with speed
at most `K`. -/
structure IsGeodesicLift (p : X) (a : ℝ → X) (K : ℝ) (Γ : ℝ → ℝ → X) (I : Set ℝ) : Prop where
  isLocalGeodesicOn : ∀ u ∈ I, ∃ v, IsLocalGeodesicOn (Γ u) v (Icc 0 1)
  start : ∀ u ∈ I, Γ u 0 = p
  endpoint : ∀ u ∈ I, Γ u 1 = a u
  dist_le : ∀ u ∈ I, ∀ u' ∈ I, ∀ t ∈ Icc (0 : ℝ) 1, dist (Γ u t) (Γ u' t) ≤ K * |u - u'|

namespace IsGeodesicLift

variable {p : X} {a : ℝ → X} {K : ℝ} {Γ Γ' : ℝ → ℝ → X} {I : Set ℝ}

theorem mono (h : IsGeodesicLift p a K Γ I) {J : Set ℝ} (hJ : J ⊆ I) :
    IsGeodesicLift p a K Γ J :=
  ⟨fun u hu => h.1 u (hJ hu), fun u hu => h.2 u (hJ hu), fun u hu => h.3 u (hJ hu),
    fun u hu u' hu' => h.4 u (hJ hu) u' (hJ hu')⟩

/-- A lift is continuous in both variables. -/
theorem continuousOn (h : IsGeodesicLift p a K Γ I) :
    ContinuousOn (fun z : ℝ × ℝ => Γ z.1 z.2) (I ×ˢ Icc 0 1) := by
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ K.toNNReal (fun u hu => ?_)
    (fun t ht => ?_)
  · obtain ⟨v, hv⟩ := h.isLocalGeodesicOn u hu
    exact hv.continuousOn
  · refine LipschitzOnWith.of_dist_le_mul fun u hu u' hu' => ?_
    rw [Real.dist_eq]
    exact (h.dist_le u hu u' hu' t ht).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (abs_nonneg _))

/-- Lifts over an interval are equal when they agree for one parameter. -/
theorem eq (hloc : ∀ x : X, ∃ r > 0, IsCATZeroSet (ball x r)) (h : IsGeodesicLift p a K Γ I)
    (h' : IsGeodesicLift p a K Γ' I) (hI : IsPreconnected I) {u₀ : ℝ} (hu₀ : u₀ ∈ I)
    (he : EqOn (Γ u₀) (Γ' u₀) (Icc 0 1)) {u : ℝ} (hu : u ∈ I) :
    EqOn (Γ u) (Γ' u) (Icc 0 1) := fun t ht =>
  dist_eq_zero.1 (dist_eq_zero_of_families hloc hI h.continuousOn h'.continuousOn
    h.isLocalGeodesicOn h'.isLocalGeodesicOn
    (fun w hw => by rw [h.start w hw, h'.start w hw, dist_self])
    (fun w hw => by rw [h.endpoint w hw, h'.endpoint w hw, dist_self]) hu₀
    (fun t ht => by rw [he ht, dist_self]) hu ht)

end IsGeodesicLift

/-- A uniform limit of local geodesics is a local geodesic. -/
theorem exists_isLocalGeodesicOn_of_tendsto (hloc : ∀ x : X, ∃ r > 0, IsCATZeroSet (ball x r))
    {c : ℕ → ℝ → X} {v : ℕ → ℝ} {c' : ℝ → X} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hc : ∀ n, IsLocalGeodesicOn (c n) (v n) (Icc 0 1))
    (h : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, dist (c n t) (c' t) ≤ b n) :
    ∃ w, IsLocalGeodesicOn c' w (Icc 0 1) := by
  have hcont : ContinuousOn c' (Icc 0 1) := by
    refine TendstoUniformlyOn.continuousOn (F := c) (p := atTop) ?_
      (Frequently.of_forall fun n => (hc n).continuousOn)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn t ht
    rw [dist_comm]
    exact (h n t ht).trans_lt hn
  have local_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ s ∈ Icc (0 : ℝ) 1 ∩ ball t δ, ∀ s' ∈ Icc (0 : ℝ) 1 ∩ ball t δ,
        dist (c n s) (c n s') = v n * |s - s'| := fun t ht => by
    obtain ⟨r, hr, hcat⟩ := hloc (c' t)
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.1 (hcont t ht) (r / 2) (half_pos hr)
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    filter_upwards [hb.eventually (gt_mem_nhds (half_pos hr))] with n hn s hs s' hs'
    refine hcat.dist_eq_of_isLocalGeodesicOn (a := max 0 (t - δ / 2)) (b := min 1 (t + δ / 2))
      ((hc n).mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))) (fun z hz => ?_) ?_ ?_
    · have hz' : z ∈ Icc (0 : ℝ) 1 :=
        ⟨(le_max_left _ _).trans hz.1, hz.2.trans (min_le_left _ _)⟩
      have hzt : dist z t < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;>
          linarith [le_max_right 0 (t - δ / 2), min_le_right 1 (t + δ / 2), hz.1, hz.2]
      rw [mem_ball]
      linarith [dist_triangle (c n z) (c' z) (c' t), h n z hz', hd hz' hzt]
    all_goals
      simp only [mem_inter_iff, mem_Icc, mem_ball, Real.dist_eq, abs_lt] at hs hs' ⊢
      constructor
      · exact max_le (by linarith) (by linarith)
      · exact le_min (by linarith) (by linarith)
  have lim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun n => c n s) atTop (𝓝 (c' s)) := fun s hs =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => h n s hs) hb)
  have scale : ∀ t ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∃ w, Tendsto v atTop (𝓝 w) ∧
      ∀ s ∈ Icc (0 : ℝ) 1 ∩ ball t δ, ∀ s' ∈ Icc (0 : ℝ) 1 ∩ ball t δ,
        dist (c' s) (c' s') = w * |s - s'| := fun t ht => by
    obtain ⟨δ, hδ, hev⟩ := local_eq t ht
    obtain ⟨s, hs, hne⟩ : ∃ s ∈ Icc (0 : ℝ) 1 ∩ ball t δ, s ≠ t := by
      rcases ht.2.lt_or_eq with hlt | rfl
      · refine ⟨min 1 (t + δ / 2), ⟨⟨le_min zero_le_one (by linarith [ht.1]), min_le_left _ _⟩, ?_⟩,
          (lt_min hlt (by linarith)).ne'⟩
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [lt_min hlt (show t < t + δ / 2 by linarith),
          min_le_right 1 (t + δ / 2)]
      · refine ⟨max 0 (1 - δ / 2), ⟨⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩, ?_⟩,
          (max_lt one_pos (by linarith)).ne⟩
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [max_lt one_pos (show 1 - δ / 2 < (1 : ℝ) by linarith),
          le_max_right 0 (1 - δ / 2)]
    have hw : Tendsto v atTop (𝓝 (dist (c' s) (c' t) / |s - t|)) := by
      refine (((lim s hs.1).dist (lim t ht)).div_const _).congr' ?_
      filter_upwards [hev] with n hn
      rw [hn s hs t ⟨ht, mem_ball_self hδ⟩,
        mul_div_cancel_right₀ _ (by simpa [sub_eq_zero] using hne)]
    refine ⟨δ, hδ, _, hw, fun x hx y hy => ?_⟩
    refine tendsto_nhds_unique ((lim x hx.1).dist (lim y hy.1)) ((hw.mul_const _).congr' ?_)
    filter_upwards [hev] with n hn using (hn x hx y hy).symm
  obtain ⟨δ, hδ, w, hw, -⟩ := scale 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨w, fun t ht => ?_⟩
  obtain ⟨δ', hδ', w', hw', heq⟩ := scale t ht
  exact ⟨δ', hδ', tendsto_nhds_unique hw' hw ▸ heq⟩

/-- **Lifting.** A Lipschitz path lifts to local geodesics from `p`, starting with a given
one. -/
theorem exists_isGeodesicLift [ProperSpace X] (hloc : ∀ x : X, ∃ r > 0, IsCATZeroSet (ball x r))
    {p : X} {a : ℝ → X} {K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, dist (a u) (a u') ≤ K * |u - u'|)
    {c : ℝ → X} {v : ℝ} (hc : IsLocalGeodesicOn c v (Icc 0 1)) (hc0 : c 0 = p)
    (hc1 : c 1 = a 0) :
    ∃ Γ, IsGeodesicLift p a K Γ (Icc 0 1) ∧ EqOn (Γ 0) c (Icc 0 1) := by
  set T := {s | s ∈ Icc (0 : ℝ) 1 ∧
    ∃ Γ, IsGeodesicLift p a K Γ (Icc 0 s) ∧ EqOn (Γ 0) c (Icc 0 1)}
  have hT0 : (0 : ℝ) ∈ T := ⟨left_mem_Icc.2 zero_le_one, fun _ => c,
    ⟨fun _ _ => ⟨v, hc⟩, fun _ _ => hc0, fun u hu => by
      rw [Icc_self, mem_singleton_iff] at hu
      rw [hu, hc1], fun u hu u' hu' t _ => by
      rw [dist_self]; exact mul_nonneg hK (abs_nonneg _)⟩, fun _ _ => rfl⟩
  -- a lift extends a little
  have extend : ∀ s ∈ T, s < 1 → ∃ s' ∈ T, s < s' := fun s ⟨hs, Γ, hΓ, hΓ0⟩ hs1 => by
    have hss : s ∈ Icc 0 s := right_mem_Icc.2 hs.1
    obtain ⟨w, hw⟩ := hΓ.isLocalGeodesicOn s hss
    obtain ⟨η, hη, hnear⟩ := hw.exists_near fun t _ => hloc (Γ s t)
    obtain ⟨ρ, hρ, hball⟩ := exists_uniform_isCATZeroSet (fun z _ => hloc z)
      (isCompact_Icc.image_of_continuousOn hw.continuousOn)
    set e := min (1 - s) (min η (ρ / 4) / (K + 1))
    have he : 0 < e := lt_min (sub_pos.2 hs1) (div_pos (lt_min hη (by positivity)) (by linarith))
    have hsmall : ∀ u ∈ Ioc s (s + e), u ∈ Icc (0 : ℝ) 1 ∧ dist (a u) (a s) ≤ K * (u - s) ∧
        K * (u - s) ≤ η ∧ K * (u - s) ≤ ρ / 4 := fun u hu => by
      have hu' : u ∈ Icc (0 : ℝ) 1 :=
        ⟨hs.1.trans hu.1.le, by linarith [hu.2, min_le_left (1 - s) (min η (ρ / 4) / (K + 1))]⟩
      have h1 := ha u hu' s hs
      rw [abs_of_pos (sub_pos.2 hu.1)] at h1
      have h2 : (u - s) * (K + 1) ≤ min η (ρ / 4) := (le_div_iff₀ (by linarith)).1
        (by linarith [hu.2, min_le_right (1 - s) (min η (ρ / 4) / (K + 1))])
      exact ⟨hu', h1, by linarith [hu.1, min_le_left η (ρ / 4)],
        by linarith [hu.1, min_le_right η (ρ / 4)]⟩
    have new : ∀ u, ∃ g : ℝ → X, u ∈ Ioc s (s + e) → (∃ z, IsLocalGeodesicOn g z (Icc 0 1)) ∧
        g 0 = p ∧ g 1 = a u ∧ ∀ t ∈ Icc (0 : ℝ) 1, dist (g t) (Γ s t) ≤ K * (u - s) := fun u => by
      by_cases hu : u ∈ Ioc s (s + e)
      · obtain ⟨-, h1, h2, -⟩ := hsmall u hu
        obtain ⟨g, z, hg, g0, g1, hgd⟩ := hnear p (a u) (by simp [hΓ.start s hss, hη.le])
          (by rw [hΓ.endpoint s hss]; exact h1.trans h2)
        refine ⟨g, fun _ => ⟨⟨z, hg⟩, g0, g1, fun t ht => (hgd t ht).trans (max_le ?_ ?_)⟩⟩
        · rw [hΓ.start s hss, dist_self]
          exact mul_nonneg hK (sub_nonneg.2 hu.1.le)
        · rwa [hΓ.endpoint s hss]
      · exact ⟨c, fun h => absurd h hu⟩
    choose g hg using new
    let Γ' : ℝ → ℝ → X := fun u => if u ≤ s then Γ u else g u
    have old : ∀ u, u ≤ s → Γ' u = Γ u := fun u hu => if_pos hu
    have fresh : ∀ u, ¬u ≤ s → Γ' u = g u := fun u hu => if_neg hu
    have he1 : s + e ≤ 1 := by linarith [min_le_left (1 - s) (min η (ρ / 4) / (K + 1))]
    refine ⟨s + e, ⟨⟨by linarith [hs.1], he1⟩, Γ', ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
      fun u hu u' hu' t ht => ?_⟩, ?_⟩, lt_add_of_pos_right s he⟩
    · by_cases h : u ≤ s
      · rw [old u h]; exact hΓ.isLocalGeodesicOn u ⟨hu.1, h⟩
      · rw [fresh u h]; exact (hg u ⟨not_le.1 h, hu.2⟩).1
    · by_cases h : u ≤ s
      · rw [old u h]; exact hΓ.start u ⟨hu.1, h⟩
      · rw [fresh u h]; exact (hg u ⟨not_le.1 h, hu.2⟩).2.1
    · by_cases h : u ≤ s
      · rw [old u h]; exact hΓ.endpoint u ⟨hu.1, h⟩
      · rw [fresh u h]; exact (hg u ⟨not_le.1 h, hu.2⟩).2.2.1
    · wlog huu : u ≤ u' generalizing u u'
      · rw [dist_comm, abs_sub_comm]
        exact this u' hu' u hu (le_of_not_ge huu)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huu)]
      by_cases h' : u' ≤ s
      · rw [old u (huu.trans h'), old u' h']
        refine (hΓ.dist_le u ⟨hu.1, huu.trans h'⟩ u' ⟨hu'.1, h'⟩ t ht).trans ?_
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huu)]
      have H' := hg u' ⟨not_le.1 h', hu'.2⟩
      rw [fresh u' h']
      by_cases h : u ≤ s
      · rw [old u h]
        have := hΓ.dist_le u ⟨hu.1, h⟩ s hss t ht
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)] at this
        linarith [dist_triangle (Γ u t) (Γ s t) (g u' t), H'.2.2.2 t ht,
          dist_comm (g u' t) (Γ s t)]
      have H := hg u ⟨not_le.1 h, hu.2⟩
      obtain ⟨⟨z, hz⟩, g0, g1, hgd⟩ := H
      obtain ⟨⟨z', hz'⟩, g0', g1', hgd'⟩ := H'
      rw [fresh u h]
      obtain ⟨hm, -, -, hm4⟩ := hsmall u ⟨not_le.1 h, hu.2⟩
      obtain ⟨hm', -, -, hm4'⟩ := hsmall u' ⟨not_le.1 h', hu'.2⟩
      refine (hz.dist_le_chord hz' (fun τ hτ => ⟨closedBall (Γ s τ) ρ,
        hball _ (mem_image_of_mem _ (Ioo_subset_Icc_self hτ)), ?_⟩) ht).trans ?_
      · have hlim : Tendsto (fun x => dist (Γ s x) (Γ s τ)) (𝓝 τ) (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.1
            (hw.continuousOn.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
        filter_upwards [hlim.eventually (ge_mem_nhds (show (0 : ℝ) < ρ / 4 by positivity)),
          Icc_mem_nhds hτ.1 hτ.2] with x hx hx'
        exact ⟨mem_closedBall.2 (by linarith [dist_triangle (g u x) (Γ s x) (Γ s τ), hgd x hx']),
          mem_closedBall.2 (by linarith [dist_triangle (g u' x) (Γ s x) (Γ s τ), hgd' x hx'])⟩
      · have h1 := ha u hm u' hm'
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huu)] at h1
        rw [g0, g0', g1, g1', dist_self, mul_zero, zero_add]
        exact (mul_le_of_le_one_left dist_nonneg ht.2).trans h1
    · rw [old 0 hs.1]
      exact hΓ0
  have hbdd : BddAbove T := ⟨1, fun s hs => hs.1.2⟩
  set S := sSup T
  have hS0 : 0 ≤ S := le_csSup hbdd hT0
  have hS1 : S ≤ 1 := csSup_le ⟨0, hT0⟩ fun s hs => hs.1.2
  suffices hS : S ∈ T by
    obtain ⟨-, Γ, hΓ, hΓ0⟩ := hS
    rcases hS1.lt_or_eq with hlt | heq
    · obtain ⟨s', hs', hlt'⟩ := extend S ⟨⟨hS0, hS1⟩, Γ, hΓ, hΓ0⟩ hlt
      exact absurd (le_csSup hbdd hs') (not_le.2 hlt')
    · exact ⟨Γ, heq ▸ hΓ, hΓ0⟩
  rcases hS0.eq_or_lt with hS0' | hS0'
  · exact hS0' ▸ hT0
  -- the lifts below the supremum fit together
  have lifts : ∀ u, ∃ Γ : ℝ → ℝ → X, u ∈ Ico 0 S →
      IsGeodesicLift p a K Γ (Icc 0 u) ∧ EqOn (Γ 0) c (Icc 0 1) := fun u => by
    by_cases hu : u ∈ Ico 0 S
    · obtain ⟨s, ⟨-, Γ, hΓ, hΓ0⟩, hus⟩ := exists_lt_of_lt_csSup ⟨0, hT0⟩ hu.2
      exact ⟨Γ, fun _ => ⟨hΓ.mono (Icc_subset_Icc_right hus.le), hΓ0⟩⟩
    · exact ⟨fun _ => c, fun h => absurd h hu⟩
  choose Φ hΦ using lifts
  have agree : ∀ u u', 0 ≤ u → u ≤ u' → u' < S → EqOn (Φ u' u) (Φ u u) (Icc 0 1) :=
    fun u u' h0 huu hu' => by
    obtain ⟨h1, h10⟩ := hΦ u' ⟨h0.trans huu, hu'⟩
    obtain ⟨h2, h20⟩ := hΦ u ⟨h0, huu.trans_lt hu'⟩
    exact (h1.mono (Icc_subset_Icc_right huu)).eq hloc h2 isPreconnected_Icc
      (left_mem_Icc.2 h0) (h10.trans h20.symm) (right_mem_Icc.2 h0)
  have lip : ∀ u u', 0 ≤ u → u ≤ u' → u' < S → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (Φ u u t) (Φ u' u' t) ≤ K * (u' - u) := fun u u' h0 huu hu' t ht => by
    obtain ⟨h1, -⟩ := hΦ u' ⟨h0.trans huu, hu'⟩
    have := h1.dist_le u ⟨h0, huu⟩ u' (right_mem_Icc.2 (h0.trans huu)) t ht
    rwa [agree u u' h0 huu hu' ht, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huu)] at this
  set b : ℕ → ℝ := fun n => S * (1 / ((n : ℝ) + 1))
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul S
  have hbpos : ∀ n, 0 < b n ∧ b n ≤ S := fun n =>
    ⟨by positivity, mul_le_of_le_one_right hS0 ((div_le_one (by positivity)).2 (by simp))⟩
  have hbmono : ∀ n m, n ≤ m → b m ≤ b n := fun n m hnm =>
    mul_le_mul_of_nonneg_left (Nat.one_div_le_one_div hnm) hS0
  let G : ℕ → ℝ → X := fun n => Φ (S - b n) (S - b n)
  have hlim : ∀ t, ∃ l, t ∈ Icc (0 : ℝ) 1 → Tendsto (fun n => G n t) atTop (𝓝 l) := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0'
        (fun n => K * b n) (fun n m hnm => (lip _ _ (by linarith [hbpos n])
          (by linarith [hbmono n m hnm]) (by linarith [(hbpos m).1]) t ht).trans
          (mul_le_mul_of_nonneg_left (by linarith [(hbpos m).1]) hK))
        (by simpa using hb.const_mul K) : CauchySeq fun n => G n t)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨c t, fun h => absurd h ht⟩
  choose cS hcS using hlim
  have hdist : ∀ u ∈ Ico 0 S, ∀ t ∈ Icc (0 : ℝ) 1, dist (Φ u u t) (cS t) ≤ K * (S - u) :=
    fun u hu t ht => by
    refine le_of_tendsto (tendsto_const_nhds.dist (hcS t ht)) ?_
    filter_upwards [hb.eventually (gt_mem_nhds (sub_pos.2 hu.2))] with n hn
    exact (lip u (S - b n) hu.1 (by linarith) (by linarith [(hbpos n).1]) t ht).trans
      (mul_le_mul_of_nonneg_left (by linarith [(hbpos n).1]) hK)
  have hb' : ∀ n, S - b n ∈ Ico 0 S := fun n =>
    ⟨by linarith [(hbpos n).2], by linarith [(hbpos n).1]⟩
  choose vn hvn using fun n => (hΦ _ (hb' n)).1.isLocalGeodesicOn _ (right_mem_Icc.2 (hb' n).1)
  obtain ⟨w, hw⟩ := exists_isLocalGeodesicOn_of_tendsto hloc (b := fun n => K * b n)
    (by simpa using hb.const_mul K) (c := G) hvn
    (fun n t ht => (hdist _ (hb' n) t ht).trans_eq (by rw [sub_sub_cancel]))
  let Γ : ℝ → ℝ → X := fun u => if u < S then Φ u u else cS
  have old : ∀ u, u < S → Γ u = Φ u u := fun u hu => if_pos hu
  have fresh : Γ S = cS := if_neg (lt_irrefl S)
  refine ⟨⟨hS0, hS1⟩, Γ, ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu u' hu' t ht => ?_⟩, ?_⟩
  · rcases hu.2.lt_or_eq with h | rfl
    · rw [old u h]; exact (hΦ u ⟨hu.1, h⟩).1.isLocalGeodesicOn u (right_mem_Icc.2 hu.1)
    · rw [fresh]; exact ⟨w, hw⟩
  · rcases hu.2.lt_or_eq with h | rfl
    · rw [old u h]; exact (hΦ u ⟨hu.1, h⟩).1.start u (right_mem_Icc.2 hu.1)
    · rw [fresh]
      refine tendsto_nhds_unique (hcS 0 (left_mem_Icc.2 zero_le_one))
        (tendsto_const_nhds.congr fun n => ?_)
      exact ((hΦ _ (hb' n)).1.start _ (right_mem_Icc.2 (hb' n).1)).symm
  · rcases hu.2.lt_or_eq with h | rfl
    · rw [old u h]; exact (hΦ u ⟨hu.1, h⟩).1.endpoint u (right_mem_Icc.2 hu.1)
    · rw [fresh]
      refine tendsto_nhds_unique (hcS 1 (right_mem_Icc.2 zero_le_one)) ?_
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        (by simpa using hb.const_mul K : Tendsto (fun n => K * b n) atTop (𝓝 0)))
      show dist (Φ _ _ 1) _ ≤ _
      rw [(hΦ _ (hb' n)).1.endpoint _ (right_mem_Icc.2 (hb' n).1)]
      refine (ha _ ⟨(hb' n).1, by linarith [(hbpos n).1]⟩ S ⟨hS0, hS1⟩).trans_eq ?_
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (hbpos n).1]
  · wlog huu : u ≤ u' generalizing u u'
    · rw [dist_comm, abs_sub_comm]
      exact this u' hu' u hu (le_of_not_ge huu)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huu)]
    rcases hu'.2.lt_or_eq with h | rfl
    · rw [old u (huu.trans_lt h), old u' h]
      exact lip u u' hu.1 huu h t ht
    rcases huu.lt_or_eq with h | rfl
    · rw [old u h, fresh]
      exact hdist u ⟨hu.1, h⟩ t ht
    · simp
  · rw [old 0 hS0']
    exact (hΦ 0 ⟨le_rfl, hS0'⟩).2

end Metric
