/-
The theorem of Cartan and Hadamard for coverings with sections.
-/
import Canon.Lemmas.Geometry.CATZero.GeodesicLift
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Covering.Basic

/-!
# The theorem of Cartan and Hadamard

In a proper geodesic space in which every point has a ball with the midpoint inequality the end
point map from the space of local geodesics at a point is a covering: over a small ball the local
geodesics move along the segments from the centre. When every covering of the space has
continuous sections through all points, there is therefore one local geodesic between any two
points and the midpoint inequality holds everywhere.

## Main definitions

* `Metric.localGeodesicsFrom p`: the local geodesics on the unit interval that start at `p`.

## Main results

* `Metric.isCoveringMap_endpoint`: the end point map is a covering.
* `Metric.isCATZeroSet_univ_of_sections`: the theorem of Cartan and Hadamard.
-/

open Set Filter
open scoped Topology

universe u

namespace Metric

section Congr

variable {X : Type*} [PseudoMetricSpace X] {γ γ' : ℝ → X} {v : ℝ} {I : Set ℝ}

/-- A curve equal to a local geodesic on the times in question is one. -/
theorem IsLocalGeodesicOn.congr (h : IsLocalGeodesicOn γ v I) (he : EqOn γ' γ I) :
    IsLocalGeodesicOn γ' v I := fun t ht => by
  obtain ⟨δ, hδ, hd⟩ := h t ht
  exact ⟨δ, hδ, fun a ha b hb => by rw [he ha.1, he hb.1]; exact hd a ha b hb⟩

end Congr

variable {X : Type u} [MetricSpace X] {p q : X}

/-- The local geodesics on the unit interval that start at `p`, as a set of continuous maps. -/
def localGeodesicsFrom (p : X) : Set C(Icc (0 : ℝ) 1, X) :=
  {c | (∃ v, IsLocalGeodesicOn (IccExtend zero_le_one c) v (Icc 0 1)) ∧
    c ⟨0, left_mem_Icc.2 zero_le_one⟩ = p}

/-- The end point of a local geodesic. -/
def endpoint (d : localGeodesicsFrom p) : X :=
  d.1 ⟨1, right_mem_Icc.2 zero_le_one⟩

/-- A local geodesic from `p` as a curve on the line. -/
noncomputable def curve (d : localGeodesicsFrom p) : ℝ → X :=
  IccExtend zero_le_one d.1

theorem dist_curve_le (d d' : localGeodesicsFrom p) (t : ℝ) :
    dist (curve d t) (curve d' t) ≤ dist d d' :=
  ContinuousMap.dist_apply_le_dist _

theorem curve_zero (d : localGeodesicsFrom p) : curve d 0 = p := by
  rw [curve, IccExtend_left]
  exact d.2.2

theorem curve_one (d : localGeodesicsFrom p) : curve d 1 = endpoint d := by
  rw [curve, IccExtend_right]
  rfl

theorem exists_curve_isLocalGeodesicOn (d : localGeodesicsFrom p) :
    ∃ v, IsLocalGeodesicOn (curve d) v (Icc 0 1) :=
  d.2.1

theorem dist_le_of_curve {d d' : localGeodesicsFrom p} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, dist (curve d t) (curve d' t) ≤ r) : dist d d' ≤ r :=
  (ContinuousMap.dist_le hr).2 fun t => by
    simpa [curve, IccExtend_of_mem zero_le_one _ t.2] using h t t.2

theorem ext_curve {d d' : localGeodesicsFrom p} (h : EqOn (curve d) (curve d') (Icc 0 1)) :
    d = d' :=
  dist_le_zero.1 (dist_le_of_curve le_rfl fun t ht => by rw [h ht, dist_self])

/-- A curve that is a local geodesic from `p` gives a point of `localGeodesicsFrom p`. -/
theorem exists_curve_eqOn {g : ℝ → X} (hg : ∃ v, IsLocalGeodesicOn g v (Icc 0 1))
    (h0 : g 0 = p) : ∃ d : localGeodesicsFrom p, EqOn (curve d) g (Icc 0 1) := by
  obtain ⟨v, hv⟩ := hg
  let f : C(Icc (0 : ℝ) 1, X) :=
    ⟨fun t => g t, continuousOn_iff_continuous_domRestrict.1 hv.continuousOn⟩
  have he : EqOn (IccExtend zero_le_one f) g (Icc 0 1) := fun t ht => by
    rw [IccExtend_of_mem zero_le_one _ ht]
    rfl
  exact ⟨⟨f, ⟨v, hv.congr he⟩, h0⟩, he⟩

/-- Near a local geodesic two local geodesics from `p` are no further apart than their ends. -/
theorem exists_dist_le_dist_endpoint (hloc : ∀ x : X, ∃ r > 0, IsCATZeroSet (ball x r))
    (d : localGeodesicsFrom p) : ∃ ρ > 0, ∀ d' d'' : localGeodesicsFrom p, dist d' d < ρ →
      dist d'' d < ρ → dist d' d'' ≤ dist (endpoint d') (endpoint d'') := by
  obtain ⟨v, hv⟩ := exists_curve_isLocalGeodesicOn d
  obtain ⟨ρ, hρ, hball⟩ := exists_uniform_isCATZeroSet (fun z _ => hloc z)
    (isCompact_Icc.image_of_continuousOn hv.continuousOn)
  refine ⟨ρ / 2, half_pos hρ, fun d' d'' h' h'' => dist_le_of_curve dist_nonneg fun t ht => ?_⟩
  obtain ⟨v', hv'⟩ := exists_curve_isLocalGeodesicOn d'
  obtain ⟨v'', hv''⟩ := exists_curve_isLocalGeodesicOn d''
  refine (hv'.dist_le_chord hv'' (fun τ hτ => ⟨closedBall (curve d τ) ρ,
    hball _ (mem_image_of_mem _ (Ioo_subset_Icc_self hτ)), ?_⟩) ht).trans ?_
  · have hlim : Tendsto (fun x => dist (curve d x) (curve d τ)) (𝓝 τ) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 (hv.continuousOn.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
    filter_upwards [hlim.eventually (ge_mem_nhds (half_pos hρ))] with x hx
    exact ⟨mem_closedBall.2 (by
        linarith [dist_triangle (curve d' x) (curve d x) (curve d τ), dist_curve_le d' d x]),
      mem_closedBall.2 (by
        linarith [dist_triangle (curve d'' x) (curve d x) (curve d τ), dist_curve_le d'' d x])⟩
  · rw [curve_zero, curve_zero, dist_self, mul_zero, zero_add, curve_one, curve_one]
    exact mul_le_of_le_one_left dist_nonneg ht.2

/-- Lifts along two paths that stay within a small distance stay that close to each other. -/
theorem exists_dist_le_of_lifts (hloc : ∀ x : X, ∃ r > 0, IsCATZeroSet (ball x r)) {a : ℝ → X}
    {K : ℝ} (hK : 0 ≤ K) {Γ : ℝ → ℝ → X} (hΓ : IsGeodesicLift p a K Γ (Icc 0 1)) :
    ∃ ρ > 0, ∀ (a' : ℝ → X) (Γ' : ℝ → ℝ → X) (e : ℝ), e ≤ ρ →
      IsGeodesicLift p a' K Γ' (Icc 0 1) → EqOn (Γ' 0) (Γ 0) (Icc 0 1) →
      (∀ u ∈ Icc (0 : ℝ) 1, dist (a u) (a' u) ≤ e) →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (Γ u t) (Γ' u t) ≤ e := by
  obtain ⟨ρ, hρ, hball⟩ := exists_uniform_isCATZeroSet (fun z _ => hloc z)
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hΓ.continuousOn)
  obtain ⟨N, hN⟩ := exists_nat_gt (K / (ρ / 4))
  have hN0 : (0 : ℝ) < N := (div_nonneg hK (by positivity)).trans_lt hN
  rw [div_lt_iff₀ (by positivity)] at hN
  refine ⟨ρ / 4, by positivity, fun a' Γ' e hle hΓ' h0 he => ?_⟩
  have he0 : 0 ≤ e := dist_nonneg.trans (he 0 (left_mem_Icc.2 zero_le_one))
  suffices h : ∀ k : ℕ, ∀ u ∈ Icc (0 : ℝ) 1, u ≤ k / N →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (Γ u t) (Γ' u t) ≤ e by
    exact fun u hu => h N u hu (by rw [div_self hN0.ne']; exact hu.2)
  intro k
  induction k with
  | zero =>
    intro u hu huk t ht
    obtain rfl : u = 0 := le_antisymm (by simpa using huk) hu.1
    rw [h0 ht, dist_self]
    exact he0
  | succ k ih =>
    intro u hu huk t ht
    set u₀ := max 0 (u - 1 / N)
    have hu₀ : u₀ ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by
      linarith [hu.2, div_nonneg zero_le_one hN0.le])⟩
    have hk : u₀ ≤ k / N := max_le (by positivity) (by
      rw [Nat.cast_succ, add_div] at huk
      linarith)
    have hK' : K * |u - u₀| ≤ ρ / 4 := by
      have : |u - u₀| ≤ 1 / N := by
        rw [abs_of_nonneg (sub_nonneg.2 (max_le hu.1 (by
          linarith [div_nonneg zero_le_one hN0.le])))]
        linarith [le_max_right 0 (u - 1 / N)]
      refine (mul_le_mul_of_nonneg_left this hK).trans ?_
      rw [mul_one_div, div_le_iff₀ hN0]
      linarith
    obtain ⟨v, hv⟩ := hΓ.isLocalGeodesicOn u hu
    obtain ⟨v', hv'⟩ := hΓ'.isLocalGeodesicOn u hu
    obtain ⟨w, hw⟩ := hΓ.isLocalGeodesicOn u₀ hu₀
    refine (hv.dist_le_chord hv' (fun τ hτ => ⟨closedBall (Γ u₀ τ) ρ,
      hball _ ⟨(u₀, τ), ⟨hu₀, Ioo_subset_Icc_self hτ⟩, rfl⟩, ?_⟩) ht).trans ?_
    · have hlim : Tendsto (fun x => dist (Γ u₀ x) (Γ u₀ τ)) (𝓝 τ) (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.1 (hw.continuousOn.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
      filter_upwards [hlim.eventually (ge_mem_nhds (show (0 : ℝ) < ρ / 4 by positivity)),
        Icc_mem_nhds hτ.1 hτ.2] with x hx hx'
      have h1 := hΓ.dist_le u hu u₀ hu₀ x hx'
      have h2 := hΓ'.dist_le u hu u₀ hu₀ x hx'
      have h3 := ih u₀ hu₀ hk x hx'
      have h4 := dist_triangle4 (Γ' u x) (Γ' u₀ x) (Γ u₀ x) (Γ u₀ τ)
      rw [dist_comm] at h3
      exact ⟨mem_closedBall.2 (by linarith [dist_triangle (Γ u x) (Γ u₀ x) (Γ u₀ τ)]),
        mem_closedBall.2 (by linarith)⟩
    · rw [hΓ.start u hu, hΓ'.start u hu, dist_self, mul_zero, zero_add, hΓ.endpoint u hu,
        hΓ'.endpoint u hu]
      exact (mul_le_of_le_one_left dist_nonneg ht.2).trans (he u hu)

/-- **The end point map on the local geodesics from a point is a covering.** -/
theorem isCoveringMap_endpoint [ProperSpace X] (hloc : ∀ x : X, ∃ r > 0, IsCATZeroSet (ball x r))
    (p : X) : IsCoveringMap (endpoint : localGeodesicsFrom p → X) := by
  have hcont : Continuous (endpoint : localGeodesicsFrom p → X) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun d d' => by
      rw [NNReal.coe_one, one_mul, ← curve_one, ← curve_one]
      exact dist_curve_le d d' 1).continuous
  intro q
  obtain ⟨r₀, hr₀, hr₀'⟩ := exists_uniform_isCATZeroSet (fun z _ => hloc z)
    (isCompact_singleton (x := q))
  have hcat : IsCATZeroSet (closedBall q r₀) := hr₀' q (mem_singleton q)
  -- segments from the centre of the ball
  have seg : ∀ w : ball q r₀, ∃ a : ℝ → X, a 0 = q ∧ a 1 = w ∧
      (∀ u ∈ Icc (0 : ℝ) 1, a u ∈ closedBall q r₀) ∧
      IsLocalGeodesicOn a (dist q w) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, dist (a u) (a u') ≤ r₀ * |u - u'| := fun w => by
    obtain ⟨a, a0, a1, hmem, ha⟩ := exists_segment isClosed_closedBall hcat.exists_midpoint
      (mem_closedBall_self hr₀.le) (ball_subset_closedBall w.2)
    exact ⟨a, a0, a1, hmem, fun t _ => ⟨1, one_pos, fun b hb b' hb' => ha b hb.1 b' hb'.1⟩,
      fun u hu u' hu' => (ha u hu u' hu').trans_le
        (mul_le_mul_of_nonneg_right (mem_ball'.1 w.2).le (abs_nonneg _))⟩
  choose a a0 a1 amem ageo alip using seg
  have conv : ∀ w w', ∀ u ∈ Icc (0 : ℝ) 1, dist (a w u) (a w' u) ≤ dist w w' := fun w w' u hu => by
    refine ((ageo w).dist_le_chord (ageo w') (fun τ hτ => ⟨_, hcat, ?_⟩) hu).trans ?_
    · filter_upwards [Icc_mem_nhds hτ.1 hτ.2] with x hx using ⟨amem w x hx, amem w' x hx⟩
    · rw [a0, a0, dist_self, mul_zero, zero_add, a1, a1]
      exact mul_le_of_le_one_left dist_nonneg hu.2
  -- the lift of a segment from a point of the fibre
  have lift : ∀ z : ball q r₀ × (endpoint ⁻¹' {q} : Set (localGeodesicsFrom p)),
      ∃ Γ, IsGeodesicLift p (a z.1) r₀ Γ (Icc 0 1) ∧ EqOn (Γ 0) (curve z.2.1) (Icc 0 1) :=
    fun z => by
      obtain ⟨v, hv⟩ := exists_curve_isLocalGeodesicOn z.2.1
      refine exists_isGeodesicLift hloc hr₀.le (alip z.1) hv (curve_zero _) ?_
      rw [curve_one, a0]
      exact z.2.2
  choose Γ hΓ hΓ0 using lift
  have hend : ∀ z, ∃ d : localGeodesicsFrom p, EqOn (curve d) (Γ z 1) (Icc 0 1) := fun z =>
    exists_curve_eqOn ((hΓ z).isLocalGeodesicOn 1 (right_mem_Icc.2 zero_le_one))
      ((hΓ z).start 1 (right_mem_Icc.2 zero_le_one))
  choose F hF using hend
  have hFend : ∀ z, endpoint (F z) = z.1 := fun z => by
    rw [← curve_one, hF z (right_mem_Icc.2 zero_le_one),
      (hΓ z).endpoint 1 (right_mem_Icc.2 zero_le_one), a1]
  let F' : ball q r₀ × (endpoint ⁻¹' {q} : Set (localGeodesicsFrom p)) →
      (endpoint ⁻¹' ball q r₀ : Set (localGeodesicsFrom p)) := fun z =>
    ⟨F z, by rw [mem_preimage, hFend]; exact z.1.2⟩
  have hbij : Function.Bijective F' := by
    constructor
    · rintro ⟨w, c⟩ ⟨w', c'⟩ h
      have h' : F (w, c) = F (w', c') := congrArg Subtype.val h
      obtain rfl : w = w' := Subtype.ext (by
        have := congrArg endpoint h'
        rwa [hFend, hFend] at this)
      have he := (hΓ (w, c)).eq hloc (hΓ (w, c')) isPreconnected_Icc
        (right_mem_Icc.2 zero_le_one) (fun t ht => by rw [← hF _ ht, ← hF _ ht, h'])
        (left_mem_Icc.2 zero_le_one)
      have : c = c' := Subtype.ext (ext_curve fun t ht => by
        rw [← hΓ0 (w, c) ht, he ht, hΓ0 (w, c') ht])
      rw [this]
    · rintro ⟨d, hd⟩
      set w : ball q r₀ := ⟨endpoint d, hd⟩
      obtain ⟨v, hv⟩ := exists_curve_isLocalGeodesicOn d
      have hflip : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
        ⟨sub_nonneg.2 hu.2, by linarith [hu.1]⟩
      obtain ⟨Δ, hΔ, hΔ0⟩ := exists_isGeodesicLift hloc (a := fun u => a w (1 - u)) hr₀.le
        (fun u hu u' hu' => by
          refine (alip w _ (hflip u hu) _ (hflip u' hu')).trans_eq ?_
          rw [sub_sub_sub_cancel_left, abs_sub_comm])
        hv (curve_zero d) (by rw [curve_one, sub_zero, a1])
      obtain ⟨c, hc⟩ := exists_curve_eqOn (hΔ.isLocalGeodesicOn 1 (right_mem_Icc.2 zero_le_one))
        (hΔ.start 1 (right_mem_Icc.2 zero_le_one))
      have hcq : endpoint c = q := by
        rw [← curve_one, hc (right_mem_Icc.2 zero_le_one),
          hΔ.endpoint 1 (right_mem_Icc.2 zero_le_one), sub_self, a0]
      have hback : IsGeodesicLift p (a w) r₀ (fun u => Δ (1 - u)) (Icc 0 1) :=
        ⟨fun u hu => hΔ.1 _ (hflip u hu), fun u hu => hΔ.2 _ (hflip u hu),
          fun u hu => by rw [hΔ.3 _ (hflip u hu), sub_sub_cancel],
          fun u hu u' hu' t ht => (hΔ.4 _ (hflip u hu) _ (hflip u' hu') t ht).trans_eq
            (by rw [sub_sub_sub_cancel_left, abs_sub_comm])⟩
      have he := (hΓ (w, ⟨c, hcq⟩)).eq hloc hback isPreconnected_Icc
        (left_mem_Icc.2 zero_le_one)
        (fun t ht => by simp only [hΓ0 _ ht, hc ht, sub_zero])
        (right_mem_Icc.2 zero_le_one)
      refine ⟨(w, ⟨c, hcq⟩), Subtype.ext (ext_curve fun t ht => ?_)⟩
      show curve (F _) t = _
      simp only [hF _ ht, he ht, sub_self, hΔ0 ht]
  let E := Equiv.ofBijective F' hbij
  have near : ∀ z, ∃ ρ > 0, ∀ w', dist w' z.1 < ρ → dist (F (w', z.2)) (F z) ≤ dist w' z.1 :=
    fun z => by
      obtain ⟨ρ, hρ, h⟩ := exists_dist_le_of_lifts hloc hr₀.le (hΓ z)
      refine ⟨ρ, hρ, fun w' hw => dist_le_of_curve dist_nonneg fun t ht => ?_⟩
      rw [hF _ ht, hF _ ht, dist_comm]
      refine h (a w') (Γ (w', z.2)) _ hw.le (hΓ (w', z.2))
        (fun t ht => by rw [hΓ0 _ ht, hΓ0 _ ht]) (fun u hu => ?_) 1
        (right_mem_Icc.2 zero_le_one) t ht
      rw [dist_comm]
      exact conv w' z.1 u hu
  have hdisc : DiscreteTopology (endpoint ⁻¹' {q} : Set (localGeodesicsFrom p)) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun c => ?_
    obtain ⟨ρ, hρ, hc⟩ := exists_dist_le_dist_endpoint hloc c.1
    refine Metric.isOpen_singleton_iff.2 ⟨ρ, hρ, fun c' hc' => Subtype.ext ?_⟩
    have := hc c'.1 c.1 hc' (by rwa [dist_self])
    rw [c'.2, c.2, dist_self] at this
    exact dist_le_zero.1 this
  have hFcont : Continuous E := by
    refine continuous_prod_of_discrete_right.2 fun c => Continuous.subtype_mk ?_ _
    refine continuous_iff_continuousAt.2 fun w => ?_
    obtain ⟨ρ, hρ, h⟩ := near (w, c)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (tendsto_iff_dist_tendsto_zero.1 (tendsto_id (x := 𝓝 w))))
    filter_upwards [ball_mem_nhds w hρ] with w' hw' using h w' hw'
  have hsymm : Continuous E.symm := by
    refine continuous_iff_continuousAt.2 fun d => ?_
    set z := E.symm d
    have hzd : F z = d.1 := congrArg Subtype.val (E.apply_symm_apply d)
    obtain ⟨ρ, hρ, h⟩ := exists_dist_le_dist_endpoint hloc d.1
    obtain ⟨ρ', hρ', h'⟩ := near z
    have hcd : Continuous fun d' : (endpoint ⁻¹' ball q r₀ : Set (localGeodesicsFrom p)) =>
        (⟨endpoint d'.1, d'.2⟩ : ball q r₀) :=
      (hcont.comp continuous_subtype_val).subtype_mk _
    have hz : (⟨endpoint d.1, d.2⟩ : ball q r₀) = z.1 := Subtype.ext (by
      show endpoint d.1 = z.1
      rw [← hzd, hFend])
    refine ContinuousAt.congr_of_eventuallyEq (f := fun d' => (⟨endpoint d'.1, d'.2⟩, z.2))
      (hcd.prodMk continuous_const).continuousAt ?_
    filter_upwards [ball_mem_nhds d hρ,
      hcd.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (lt_min hρ hρ'))]
      with d' hd' hw'
    rw [mem_preimage, mem_ball, hz, lt_min_iff] at hw'
    have hFd : F (⟨endpoint d'.1, d'.2⟩, z.2) = d'.1 := by
      refine dist_le_zero.1 ?_
      have := h (F (⟨endpoint d'.1, d'.2⟩, z.2)) d'.1
        (by rw [← hzd]; exact (h' _ hw'.2).trans_lt hw'.1) hd'
      rwa [hFend, dist_self] at this
    exact (E.symm_apply_eq).2 (Subtype.ext hFd.symm)
  refine ⟨hdisc, ball q r₀, mem_ball_self hr₀, isOpen_ball, isOpen_ball.preimage hcont,
    (Homeomorph.mk E hFcont hsymm).symm, fun d => ?_⟩
  show ((E.symm d).1 : X) = endpoint d.1
  rw [← hFend]
  exact congrArg endpoint (congrArg Subtype.val (E.apply_symm_apply d))

variable (hloc : ∀ x : X, ∃ r > 0, IsCATZeroSet (ball x r))
  (hsec : ∀ {E : Type u} [TopologicalSpace E] (π : E → X), IsCoveringMap π → ∀ e : E,
    ∃ s : X → E, Continuous s ∧ (∀ x, π (s x) = x) ∧ s (π e) = e)
include hloc hsec

/-- When coverings have sections, two local geodesics with the same ends are equal. -/
theorem eqOn_of_sections [ProperSpace X] {c c' : ℝ → X} {v v' : ℝ}
    (hc : IsLocalGeodesicOn c v (Icc 0 1)) (hc' : IsLocalGeodesicOn c' v' (Icc 0 1))
    (h0 : c 0 = c' 0) (h1 : c 1 = c' 1) : EqOn c c' (Icc 0 1) := by
  obtain ⟨e, he⟩ := exists_curve_eqOn (p := c 0) (g := fun _ => c 0)
    ⟨0, fun _ _ => ⟨1, one_pos, fun _ _ _ _ => by simp⟩⟩ rfl
  obtain ⟨s, hs, hsπ, hse⟩ := hsec _ (isCoveringMap_endpoint hloc (c 0)) e
  have hep : endpoint e = c 0 := by rw [← curve_one, he (right_mem_Icc.2 zero_le_one)]
  rw [hep] at hse
  have key : ∀ {g : ℝ → X} {w : ℝ}, IsLocalGeodesicOn g w (Icc 0 1) → g 0 = c 0 →
      ∀ t ∈ Icc (0 : ℝ) 1, g t = curve (s (g 1)) t := fun hg hg0 t ht =>
    dist_eq_zero.1 (dist_eq_zero_of_section hloc (G := fun x => curve (s x))
      (Continuous.continuousOn (show Continuous fun z : X × ℝ =>
          (s z.1).1 (projIcc 0 1 zero_le_one z.2) by fun_prop))
      (fun x => exists_curve_isLocalGeodesicOn _) (fun x => curve_zero _)
      (fun x => by rw [curve_one, hsπ]) (fun t ht => by rw [hse, he ht]) hg hg0 ht)
  intro t ht
  rw [key hc rfl t ht, key hc' h0.symm t ht, h1]

/-- **The theorem of Cartan and Hadamard.** A proper geodesic space in which every point has a
ball with the midpoint inequality and whose coverings have sections through every point
satisfies the midpoint inequality everywhere. -/
theorem isCATZeroSet_univ_of_sections [ProperSpace X] (hgeo : HasGeodesics X) :
    IsCATZeroSet (univ : Set X) :=
  isCATZeroSet_univ hloc hgeo fun hc hc' h0 h1 _ ht => by
    rw [eqOn_of_sections hloc hsec hc hc' h0 h1 ht, dist_self]

end Metric
