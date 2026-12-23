/-
From balls with the midpoint inequality to the whole space.
-/
import Canon.Lemmas.Geometry.CATZero.Continuation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Connected.Clopen

/-!
# The local-to-global theorem for the midpoint inequality

A proper geodesic space that is covered by balls with the midpoint inequality and has only one
local geodesic between any two points satisfies the inequality everywhere. The fan of geodesics
from a point to a short segment is cut into thin quadrilaterals, and the Euclidean bounds for
these are added up with the inequality of Cauchy and Schwarz.

Local geodesics with given ends are unique when they can be chosen continuously: two continuous
families with the same ends that agree for one parameter agree for all.

## Main results

* `Metric.dist_eq_zero_of_families`: rigidity of families of local geodesics.
* `Metric.dist_eq_zero_of_section`: a continuous choice of local geodesics from a point is the
  only one.
* `Metric.eventually_sq_dist_le`: the convexity at one time, with hypotheses along one geodesic.
* `Metric.isCATZeroSet_univ`: local to global.
-/

open Set Filter
open scoped Topology

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- Two continuous families of local geodesics over a connected set of parameters that have the
same ends and agree for one parameter agree for all. -/
theorem dist_eq_zero_of_families (hloc : ∀ x : X, ∃ r > 0, IsCATZeroSet (ball x r))
    {A : Type*} [TopologicalSpace A] {S : Set A} (hS : IsPreconnected S) {H H' : A → ℝ → X}
    (hc : ContinuousOn (fun z : A × ℝ => H z.1 z.2) (S ×ˢ Icc 0 1))
    (hc' : ContinuousOn (fun z : A × ℝ => H' z.1 z.2) (S ×ˢ Icc 0 1))
    (hgeo : ∀ a ∈ S, ∃ v, IsLocalGeodesicOn (H a) v (Icc 0 1))
    (hgeo' : ∀ a ∈ S, ∃ v, IsLocalGeodesicOn (H' a) v (Icc 0 1))
    (h0 : ∀ a ∈ S, dist (H a 0) (H' a 0) = 0) (h1 : ∀ a ∈ S, dist (H a 1) (H' a 1) = 0)
    {a₀ : A} (ha₀ : a₀ ∈ S) (he : ∀ t ∈ Icc (0 : ℝ) 1, dist (H a₀ t) (H' a₀ t) = 0)
    {a : A} (ha : a ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : dist (H a t) (H' a t) = 0 := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  set T := {b : S | ∀ t ∈ Icc (0 : ℝ) 1, dist (H b t) (H' b t) = 0}
  suffices hT : IsClopen T by
    have := hT.eq_univ ⟨⟨a₀, ha₀⟩, he⟩
    exact (this.symm ▸ mem_univ (⟨a, ha⟩ : S) : (⟨a, ha⟩ : S) ∈ T) t ht
  constructor
  · rw [show T = ⋂ t ∈ Icc (0 : ℝ) 1, {b : S | dist (H b t) (H' b t) = 0} by ext; simp [T]]
    refine isClosed_biInter fun t ht => isClosed_eq (Continuous.dist ?_ ?_) continuous_const
    · exact hc.comp_continuous (f := fun b : S => ((b : A), t))
        (continuous_subtype_val.prodMk continuous_const) fun b => ⟨b.2, ht⟩
    · exact hc'.comp_continuous (f := fun b : S => ((b : A), t))
        (continuous_subtype_val.prodMk continuous_const) fun b => ⟨b.2, ht⟩
  rw [isOpen_iff_mem_nhds]
  rintro ⟨b, hb⟩ hbT
  obtain ⟨v, hv⟩ := hgeo b hb
  obtain ⟨ρ, hρ, hball⟩ :=
    exists_uniform_isCATZeroSet (fun w _ => hloc w)
      (isCompact_Icc.image_of_continuousOn hv.continuousOn)
  obtain ⟨V, hV, hVd⟩ := isCompact_Icc.mem_uniformity_of_prod (f := H) (k := Icc 0 1) hc hb
    (dist_mem_uniformity (show (0 : ℝ) < ρ / 3 by positivity))
  obtain ⟨V', hV', hVd'⟩ := isCompact_Icc.mem_uniformity_of_prod (f := H') (k := Icc 0 1) hc' hb
    (dist_mem_uniformity (show (0 : ℝ) < ρ / 3 by positivity))
  filter_upwards [preimage_coe_mem_nhds_subtype.2 (inter_mem hV hV')] with z hz t ht
  obtain ⟨w, hw⟩ := hgeo z z.2
  obtain ⟨w', hw'⟩ := hgeo' z z.2
  refine le_antisymm ((hw.dist_le_chord hw' (fun τ hτ =>
    ⟨closedBall (H b τ) ρ, hball _ (mem_image_of_mem _ (Ioo_subset_Icc_self hτ)), ?_⟩) ht).trans ?_)
    dist_nonneg
  · have hlim : Tendsto (fun u => dist (H b u) (H b τ)) (𝓝 τ) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 (hv.continuousOn.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
    filter_upwards [hlim.eventually (ge_mem_nhds (show (0 : ℝ) < ρ / 3 by positivity)),
      Icc_mem_nhds hτ.1 hτ.2] with u hu hu'
    have e : dist (H z u) (H b u) < ρ / 3 := hVd z hz.1 u hu'
    have e' : dist (H' z u) (H' b u) < ρ / 3 := hVd' z hz.2 u hu'
    exact ⟨mem_closedBall.2 (by linarith [dist_triangle (H z u) (H b u) (H b τ)]),
      mem_closedBall.2 (by
        linarith [dist_triangle4 (H' z u) (H' b u) (H b u) (H b τ), hbT u hu',
          dist_comm (H' b u) (H b u)])⟩
  · rw [h0 z z.2, h1 z z.2]
    simp

/-- A continuous choice of local geodesics from a point, constant at the point itself, is the
only one. -/
theorem dist_eq_zero_of_section (hloc : ∀ x : X, ∃ r > 0, IsCATZeroSet (ball x r)) {p : X}
    {G : X → ℝ → X} (hG : ContinuousOn (fun z : X × ℝ => G z.1 z.2) (univ ×ˢ Icc 0 1))
    (hgeo : ∀ q, ∃ v, IsLocalGeodesicOn (G q) v (Icc 0 1)) (hG0 : ∀ q, G q 0 = p)
    (hG1 : ∀ q, G q 1 = q) (hGp : ∀ t ∈ Icc (0 : ℝ) 1, G p t = p) {c : ℝ → X} {v : ℝ}
    (hc : IsLocalGeodesicOn c v (Icc 0 1)) (hc0 : c 0 = p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (c t) (G (c 1) t) = 0 := by
  have hmul : MapsTo (fun z : ℝ × ℝ => z.1 * z.2) (Icc 0 1 ×ˢ Icc 0 1) (Icc 0 1) := fun z hz =>
    ⟨mul_nonneg hz.1.1 hz.2.1, mul_le_one₀ hz.1.2 hz.2.1 hz.2.2⟩
  have := dist_eq_zero_of_families hloc (S := Icc (0 : ℝ) 1) isPreconnected_Icc
    (H := fun a t => c (a * t)) (H' := fun a => G (c a))
    (hc.continuousOn.comp (by fun_prop) hmul)
    (hG.comp ((hc.continuousOn.comp continuous_fst.continuousOn fun z hz => hz.1).prodMk
      continuous_snd.continuousOn) fun z hz => ⟨mem_univ _, hz.2⟩)
    (fun a ha => ⟨v * |a|, by
      simpa using hc.comp_affine (p := 0) (q := a) (J := Icc 0 1) fun s hs => by
        simpa using hmul (mk_mem_prod ha hs)⟩)
    (fun a _ => hgeo _) (fun a _ => by simp [hG0, hc0]) (fun a _ => by simp [hG1])
    (a₀ := 0) (left_mem_Icc.2 zero_le_one) (fun t ht => by simp [hc0, hGp t ht])
    (a := 1) (right_mem_Icc.2 zero_le_one) ht
  simpa using this

/-- The bound at the midpoint for two nearby ends, the space having uniform balls along the
geodesic from the corner to the midpoint. -/
theorem sq_dist_le_of_fan [CompleteSpace X] {p y z m : X} {ρ : ℝ} {σ σy σz : ℝ → X}
    (hρ : 0 < ρ) (hball : ∀ t ∈ Icc (0 : ℝ) 1, IsCATZeroSet (closedBall (σ t) ρ))
    (hσ1 : σ 1 = m) (hy0 : σy 0 = p) (hy1 : σy 1 = y) (hz0 : σz 0 = p) (hz1 : σz 1 = z)
    (hσ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, dist (σ u) (σ w) = dist p m * |u - w|)
    (hσy : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, dist (σy u) (σy w) = dist p y * |u - w|)
    (hσz : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, dist (σz u) (σz w) = dist p z * |u - w|)
    (hny : ∀ t ∈ Icc (0 : ℝ) 1, dist (σy t) (σ t) ≤ ρ / 4)
    (hnz : ∀ t ∈ Icc (0 : ℝ) 1, dist (σz t) (σ t) ≤ ρ / 4) (hm : IsMidpoint m y z) :
    dist p m ^ 2 ≤ (dist p y ^ 2 + dist p z ^ 2) / 2 - dist y z ^ 2 / 4 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (dist p m / (ρ / 4))
  have hK0 : (0 : ℝ) < K := (div_nonneg dist_nonneg (by positivity)).trans_lt hK
  have hK' : dist p m / K ≤ ρ / 4 := by
    rw [div_le_iff₀ hK0]
    rw [div_lt_iff₀ (by positivity)] at hK
    linarith
  let θ : ℕ → ℝ := fun k => min ((k : ℝ) / K) 1
  have hθ : ∀ k, θ k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hθ' : ∀ k ≤ K, θ k = k / K := fun k hk =>
    min_eq_left ((div_le_one hK0).2 (Nat.cast_le.2 hk))
  have hstep : ∀ k < K, |θ k - θ (k + 1)| = 1 / K := fun k hk => by
    rw [hθ' k hk.le, hθ' (k + 1) hk, ← sub_div, abs_div, Nat.abs_cast]
    simp
  have hcat : ∀ k, IsCATZeroSet (closedBall (σ (θ k)) ρ) := fun k => hball _ (hθ k)
  have hin : ∀ k, σy (θ k) ∈ closedBall (σ (θ k)) (ρ / 4) ∧
      σz (θ k) ∈ closedBall (σ (θ k)) (ρ / 4) := fun k =>
    ⟨mem_closedBall.2 (hny _ (hθ k)), mem_closedBall.2 (hnz _ (hθ k))⟩
  -- the middle points of the rungs
  choose g hg hgm using fun k =>
    ((hcat k).closedBall_mono (by positivity) (by linarith : ρ / 4 ≤ ρ)).exists_midpoint
      _ (hin k).1 _ (hin k).2
  set δ : ℕ → ℝ := fun k => dist (σy (θ k)) (σz (θ k))
  have hbound : ∀ k < K, dist (g k) (g (k + 1)) ^ 2 ≤
      ((dist p y / K) ^ 2 + (dist p z / K) ^ 2) / 2 - (δ k - δ (k + 1)) ^ 2 / 4 := fun k hk => by
    have near : ∀ {w : X}, w ∈ closedBall (σ (θ (k + 1))) (ρ / 4) →
        w ∈ closedBall (σ (θ k)) ρ := fun {w} hw => by
      rw [mem_closedBall] at hw ⊢
      have := dist_triangle w (σ (θ (k + 1))) (σ (θ k))
      rw [hσ _ (hθ (k + 1)) _ (hθ k), abs_sub_comm, hstep k hk, mul_one_div] at this
      linarith
    have here : ∀ {w : X}, w ∈ closedBall (σ (θ k)) (ρ / 4) → w ∈ closedBall (σ (θ k)) ρ :=
      fun hw => closedBall_subset_closedBall (by linarith) hw
    obtain ⟨γ, e0, e1, hγs, hγ⟩ := exists_segment isClosed_closedBall (hcat k).exists_midpoint
      (here (hin k).1) (near (hin (k + 1)).2)
    have := (hcat k).sq_dist_midpoint_midpoint_le (here (hin k).1) (here (hin k).2)
      (near (hin (k + 1)).1) (here (hg k)) (near (hg (k + 1))) (hgm k) (hgm (k + 1)) hγs e0 e1 hγ
    rwa [hσy _ (hθ k) _ (hθ (k + 1)), hσz _ (hθ k) _ (hθ (k + 1)), hstep k hk, mul_one_div,
      mul_one_div] at this
  have h0 : dist p (g 0) = 0 := by
    have e := (hgm 0).1
    rw [show θ 0 = 0 by simp [θ], hy0, hz0, dist_self, zero_div] at e
    exact e
  have hend : dist (g K) m = 0 := by
    have e : θ K = 1 := by rw [hθ' K le_rfl, div_self hK0.ne']
    have hyz := hin K
    have hmem : m ∈ closedBall (σ (θ K)) ρ := by rw [e, hσ1]; exact mem_closedBall_self hρ.le
    refine (hcat K).dist_eq_zero_of_isMidpoint (closedBall_subset_closedBall (by linarith) hyz.1)
      (closedBall_subset_closedBall (by linarith) hyz.2)
      (closedBall_subset_closedBall (by linarith) (hg K)) hmem (hgm K) ?_
    rw [e, hy1, hz1]
    exact hm
  have hsum : dist p m ≤ ∑ k ∈ Finset.range K, dist (g k) (g (k + 1)) := by
    linarith [dist_triangle4 p (g 0) (g K) m, dist_le_range_sum_dist g K]
  have hsq := (pow_le_pow_left₀ dist_nonneg hsum 2).trans sq_sum_le_card_mul_sum_sq
  have htot := Finset.sum_le_sum fun k hk => hbound k (Finset.mem_range.1 hk)
  have htele : (δ 0 - δ K) ^ 2 ≤ K * ∑ k ∈ Finset.range K, (δ k - δ (k + 1)) ^ 2 := by
    rw [← Finset.sum_range_sub']
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range K) (f := fun k => δ k - δ (k + 1))
  have hd0 : δ 0 = 0 := by simp [δ, θ, hy0, hz0]
  have hdK : δ K = dist y z := by simp [δ, hθ' K le_rfl, div_self hK0.ne', hy1, hz1]
  rw [hd0, hdK, zero_sub, neg_sq] at htele
  rw [Finset.card_range] at hsq
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    div_eq_mul_inv (_ ^ 2) (4 : ℝ), ← Finset.sum_mul] at htot
  have h2 := mul_le_mul_of_nonneg_left htot hK0.le
  rw [mul_sub, show (K : ℝ) * (K * (((dist p y / K) ^ 2 + (dist p z / K) ^ 2) / 2)) =
    (dist p y ^ 2 + dist p z ^ 2) / 2 by field_simp] at h2
  linarith

/-- **Patchwork.** Where there are balls with the midpoint inequality along a geodesic from `x`
to an interior point of a local geodesic, and one short local geodesic from `x` to each point
near that point, the squared distance to `x` is as convex there as in the plane. -/
theorem eventually_sq_dist_le [ProperSpace X] (hgeo : HasGeodesics X) {x : X} {γ : ℝ → X}
    {L t : ℝ} {I : Set ℝ} (hγ : IsLocalGeodesicOn γ L I) (hI : I ∈ 𝓝 t) {σ : ℝ → X}
    (hσ0 : σ 0 = x) (hσ1 : σ 1 = γ t)
    (hσ : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, dist (σ a) (σ b) = dist x (γ t) * |a - b|)
    (hloc : ∀ u ∈ Icc (0 : ℝ) 1, ∃ r > 0, IsCATZeroSet (ball (σ u) r)) {B η : ℝ}
    (hB : dist x (γ t) < B) (hη : 0 < η)
    (huniq : ∀ {c c' : ℝ → X} {v v' : ℝ}, IsLocalGeodesicOn c v (Icc 0 1) →
      IsLocalGeodesicOn c' v' (Icc 0 1) → v < B → v' < B → c 0 = x → c' 0 = x → c 1 = c' 1 →
        dist (c 1) (γ t) < η → ∀ u ∈ Icc (0 : ℝ) 1, dist (c u) (c' u) = 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      2 * dist x (γ t) ^ 2 + 2 * (L * h) ^ 2 ≤
        dist x (γ (t - h)) ^ 2 + dist x (γ (t + h)) ^ 2 := by
  have hσl : IsLocalGeodesicOn σ (dist x (γ t)) (Icc 0 1) := fun u _ =>
    ⟨1, one_pos, fun a ha b hb => hσ a ha.1 b hb.1⟩
  obtain ⟨η', hη', hnear⟩ := hσl.exists_near hloc
  obtain ⟨ρ, hρ, hball⟩ := exists_uniform_isCATZeroSet
    (K := σ '' Icc 0 1) (by rintro _ ⟨u, hu, rfl⟩; exact hloc u hu)
    (isCompact_Icc.image_of_continuousOn hσl.continuousOn)
  set C := min (min (η / 2) η') (min (ρ / 4) ((B - dist x (γ t)) / 2))
  have hC : 0 < C := lt_min (lt_min (half_pos hη) hη')
    (lt_min (by positivity) (half_pos (sub_pos.2 hB)))
  have hC₁ : C ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hC₂ : C ≤ η' := (min_le_left _ _).trans (min_le_right _ _)
  have hC₃ : C ≤ ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hC₄ : C ≤ (B - dist x (γ t)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- the geodesics to the points near `γ t` stay near `σ`
  have close : ∀ w, dist w (γ t) ≤ C → ∃ σw : ℝ → X, σw 0 = x ∧ σw 1 = w ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, dist (σw a) (σw b) = dist x w * |a - b|) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, dist (σw u) (σ u) ≤ ρ / 4 := fun w hw => by
    obtain ⟨σw, w0, w1, hσw⟩ := hgeo x w
    obtain ⟨c, v, hc, c0, c1, hcn⟩ := hnear x w (by simp [hσ0, hη'.le])
      (by rw [hσ1]; exact hw.trans hC₂)
    have hmax : ∀ u ∈ Icc (0 : ℝ) 1, dist (c u) (σ u) ≤ C := fun u hu => by
      refine (hcn u hu).trans (max_le ?_ (by rwa [hσ1]))
      simp [hσ0, hC.le]
    have hv : v < B := by
      -- the distance to `σ` is convex and vanishes at time `0`
      have hchord : ∀ u ∈ Icc (0 : ℝ) 1, dist (c u) (σ u) ≤ u * C := fun u hu => by
        refine (hc.dist_le_chord hσl (fun τ hτ =>
          ⟨closedBall (σ τ) ρ, hball _ (mem_image_of_mem _ (Ioo_subset_Icc_self hτ)), ?_⟩) hu).trans
          ?_
        · have hlim : Tendsto (fun u => dist (σ u) (σ τ)) (𝓝 τ) (𝓝 0) :=
            tendsto_iff_dist_tendsto_zero.1
              (hσl.continuousOn.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
          filter_upwards [hlim.eventually (ge_mem_nhds (show (0 : ℝ) < ρ / 4 by positivity)),
            Icc_mem_nhds hτ.1 hτ.2] with z hz hz'
          exact ⟨mem_closedBall.2 (by linarith [dist_triangle (c z) (σ z) (σ τ), hmax z hz']),
            mem_closedBall.2 (by linarith)⟩
        · rw [c0, hσ0, dist_self, mul_zero, zero_add, c1, hσ1]
          exact mul_le_mul_of_nonneg_left hw hu.1
      obtain ⟨δ, hδ, hd⟩ := hc 0 (left_mem_Icc.2 zero_le_one)
      set e := min (δ / 2) 1
      have he : 0 < e := lt_min (half_pos hδ) one_pos
      have he' : e ∈ Icc (0 : ℝ) 1 := ⟨he.le, min_le_right _ _⟩
      have h1 := hd 0 ⟨left_mem_Icc.2 zero_le_one, mem_ball_self hδ⟩ e ⟨he', by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos he]
        linarith [min_le_left (δ / 2) 1]⟩
      have h2 := hσ 0 (left_mem_Icc.2 zero_le_one) e he'
      rw [c0, zero_sub, abs_neg, abs_of_pos he] at h1
      rw [hσ0, zero_sub, abs_neg, abs_of_pos he] at h2
      have h3 := hchord e he'
      have h4 : v * e ≤ (dist x (γ t) + C) * e := by
        linarith [dist_triangle x (σ e) (c e), dist_comm (σ e) (c e)]
      linarith [le_of_mul_le_mul_right h4 he]
    refine ⟨σw, w0, w1, hσw, fun u hu => ?_⟩
    have := huniq (fun u _ => ⟨1, one_pos, fun a ha b hb => hσw a ha.1 b hb.1⟩) hc
      (by linarith [dist_triangle x (γ t) w, dist_comm (γ t) w]) hv w0 c0 (w1.trans c1.symm)
      (by rw [w1]; linarith) u hu
    linarith [dist_triangle (σw u) (c u) (σ u), hmax u hu]
  obtain ⟨δ, hδ, hd⟩ := hγ t (mem_of_mem_nhds hI)
  obtain ⟨ε, hε, hεI⟩ := mem_nhds_iff.1 hI
  have hLC : Tendsto (fun h : ℝ => L * h) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul L).tendsto (0 : ℝ)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hδ hε)),
    (hLC.eventually (Iio_mem_nhds hC)).filter_mono nhdsWithin_le_nhds]
    with h (hh : 0 < h) (hh' : h < min δ ε) (hLh : L * h < C)
  have hmem : ∀ u ∈ Icc (t - h) (t + h), u ∈ I ∩ ball t δ := fun u hu => by
    have : |u - t| ≤ h := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨hεI (mem_ball.2 (this.trans_lt (hh'.trans_le (min_le_right _ _)))),
      mem_ball.2 (this.trans_lt (hh'.trans_le (min_le_left _ _)))⟩
  have hmid : IsMidpoint (γ t) (γ (t - h)) (γ (t + h)) := by
    have := isMidpoint_of_dist_eq (c := γ) (show t - h ≤ t + h by linarith) fun u hu w hw =>
      hd u (hmem u hu) w (hmem w hw)
    rwa [show (t - h + (t + h)) / 2 = t by ring] at this
  have hlr : dist (γ (t - h)) (γ (t + h)) = 2 * (L * h) := by
    rw [hd _ (hmem _ ⟨le_rfl, by linarith⟩) _ (hmem _ ⟨by linarith, le_rfl⟩),
      show t - h - (t + h) = -(2 * h) by ring, abs_neg, abs_of_pos (by positivity)]
    ring
  obtain ⟨σy, y0, y1, hσy, hny⟩ := close (γ (t - h)) (by rw [hmid.1, hlr]; linarith)
  obtain ⟨σz, z0, z1, hσz, hnz⟩ := close (γ (t + h))
    (by rw [dist_comm, hmid.2, hlr]; linarith)
  have := sq_dist_le_of_fan hρ (fun u hu => hball _ (mem_image_of_mem _ hu)) hσ1 y0 y1 z0 z1 hσ
    hσy hσz hny hnz hmid
  rw [hlr] at this
  linarith

/-- **Local to global.** A proper geodesic space covered by balls with the midpoint inequality,
with only one local geodesic between any two points, satisfies the inequality everywhere. -/
theorem isCATZeroSet_univ [ProperSpace X] (hloc : ∀ x : X, ∃ r > 0, IsCATZeroSet (ball x r))
    (hgeo : HasGeodesics X)
    (huniq : ∀ {c c' : ℝ → X} {v v' : ℝ}, IsLocalGeodesicOn c v (Icc 0 1) →
      IsLocalGeodesicOn c' v' (Icc 0 1) → c 0 = c' 0 → c 1 = c' 1 →
        ∀ t ∈ Icc (0 : ℝ) 1, dist (c t) (c' t) = 0) :
    IsCATZeroSet (univ : Set X) := by
  refine ⟨fun y _ z _ => ?_, fun p _ y _ z _ m _ hm => ?_⟩
  · obtain ⟨γ, h0, h1, hγ⟩ := hgeo y z
    refine ⟨γ ((0 + 1) / 2), trivial, ?_⟩
    have := isMidpoint_of_dist_eq zero_le_one hγ
    rwa [h0, h1] at this
  -- a geodesic from `y` through `m` to `z`
  obtain ⟨α, a0, a1, hα⟩ := hgeo y m
  obtain ⟨β, b0, b1, hβ⟩ := hgeo m z
  set L := dist y z
  rw [hm.1] at hα
  rw [hm.2] at hβ
  let γ : ℝ → X := fun t => if t ≤ 1 / 2 then α (2 * t) else β (2 * t - 1)
  have h0 : γ 0 = y := by simp [γ, a0]
  have h1 : γ 1 = z := by norm_num [γ, b1]
  have hhalf : γ (1 / 2) = m := by simp [γ, a1]
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → dist (γ s) (γ t) ≤ L * (t - s) :=
    fun s hs t ht hst => by
      simp only [γ]
      split_ifs with e e'
      · rw [hα _ ⟨by linarith [hs.1], by linarith⟩ _ ⟨by linarith [ht.1], by linarith⟩,
          abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have u := hα (2 * s) ⟨by linarith [hs.1], by linarith⟩ 1 (right_mem_Icc.2 zero_le_one)
        have w := hβ 0 (left_mem_Icc.2 zero_le_one) (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
        rw [a1, abs_sub_comm, abs_of_nonneg (by linarith)] at u
        rw [b0, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at w
        linarith [dist_triangle (α (2 * s)) m (β (2 * t - 1))]
      · exact absurd (hst.trans ‹_›) e
      · rw [hβ _ ⟨by linarith, by linarith [hs.2]⟩ _ ⟨by linarith, by linarith [ht.2]⟩,
          abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = L * |s - t| := by
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]
      exact this t ht s hs (le_of_not_ge hst)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    refine le_antisymm (hle s hs t ht hst) ?_
    have t1 := hle 0 (left_mem_Icc.2 zero_le_one) s hs hs.1
    have t2 := hle t ht 1 (right_mem_Icc.2 zero_le_one) ht.2
    rw [h0] at t1
    rw [h1] at t2
    linarith [dist_triangle4 y (γ s) (γ t) z]
  have hLip : ContinuousOn γ (Icc 0 1) := IsLocalGeodesicOn.continuousOn (v := L) fun t _ =>
    ⟨1, one_pos, fun a ha b hb => hγ a ha.1 b hb.1⟩
  suffices key : ∀ t ∈ Icc (0 : ℝ) 1, dist p (γ t) ^ 2 - L ^ 2 * t ^ 2 ≤
      (1 - t) * (dist p (γ 0) ^ 2 - L ^ 2 * 0 ^ 2) + t * (dist p (γ 1) ^ 2 - L ^ 2 * 1 ^ 2) by
    have := key (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hhalf, h0, h1] at this
    linarith
  refine fun t ht => le_chord_of_locally_midpoint_convex
    (f := fun u => dist p (γ u) ^ 2 - L ^ 2 * u ^ 2) ?_ (fun τ hτ => ?_) ht
  · exact ((continuous_dist.comp_continuousOn
      (continuousOn_const.prodMk hLip)).pow 2).sub (by fun_prop)
  obtain ⟨σ, s0, s1, hσ⟩ := hgeo p (γ τ)
  have hev := eventually_sq_dist_le hgeo (γ := γ) (L := L) (I := Icc 0 1)
    (fun _ _ => ⟨1, one_pos, fun a ha b hb => hγ a ha.1 b hb.1⟩) (Icc_mem_nhds hτ.1 hτ.2) s0 s1 hσ
    (fun u _ => hloc (σ u)) (lt_add_one _) one_pos
    (fun hc hc' _ _ h h' h'' _ => huniq hc hc' (h.trans h'.symm) h'')
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨ε, hε, fun e he hle' => ?_⟩
  have h2 : 2 * dist p (γ τ) ^ 2 + 2 * (L * e) ^ 2 ≤
      dist p (γ (τ - e)) ^ 2 + dist p (γ (τ + e)) ^ 2 := hsub ⟨he, hle'⟩
  linarith

end Metric
