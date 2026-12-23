import Canon.Lemmas.GarsideBaxter.CATZero.Ball
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Function

/-!
# Families of geodesics from a point

Let every point of `U` have a ball with the midpoint inequality, let `σ t` be geodesics in `U`
from one point `p`, parametrised by `[0, 1]` and depending continuously on `t`, and let their
other ends move at speed `c` locally. Then `dist p (σ t 1) ^ 2 - c ^ 2 * t ^ 2` is convex. This is
the comparison with the plane along a family that need not lie in one small ball.

* `GarsideBaxter.CATZero.IsGeodesicFamily`: the family.
* `GarsideBaxter.CATZero.IsGeodesicFamily.convexOn_sq_dist_sub`: convexity.
-/

open Set EMetric Metric Filter Topology

namespace GarsideBaxter.CATZero

/-- A continuous function that is midpoint convex near each point of an interval is convex. -/
theorem convexOn_of_local_midpoint {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hmid : ∀ w ∈ Ioo a b, ∃ δ > 0, ∀ h ∈ Ioc (0 : ℝ) δ, a ≤ w - h → w + h ≤ b →
      f w ≤ (f (w - h) + f (w + h)) / 2) :
    ConvexOn ℝ (Icc a b) f := by
  refine LinearOrder.convexOn_of_lt (convex_Icc a b) fun x hx y hy hxy s t hs ht hst => ?_
  simp only [smul_eq_mul]
  have hmaps : MapsTo (fun u => x + u) (Icc 0 (y - x)) (Icc a b) := fun u hu =>
    ⟨by linarith [hu.1, hx.1], by linarith [hu.2, hy.2]⟩
  have key := le_chord_of_local_midpoint (L := y - x) (f := fun u => f (x + u))
    (hf.comp (Continuous.continuousOn (by fun_prop)) hmaps) (fun w hw => by
      obtain ⟨δ, hδ, h⟩ := hmid (x + w)
        ⟨by linarith [hw.1, hx.1], by linarith [hw.2, hy.2]⟩
      refine ⟨δ, hδ, fun k hk hkw hwk => ?_⟩
      have := h k hk (by linarith [hx.1]) (by linarith [hy.2])
      rwa [show x + w - k = x + (w - k) by ring, show x + w + k = x + (w + k) by ring] at this)
    (s := t * (y - x))
    ⟨mul_nonneg ht.le (sub_nonneg.2 hxy.le),
      mul_le_of_le_one_left (sub_nonneg.2 hxy.le) (by linarith)⟩
  rw [mul_div_assoc, div_self (sub_pos.2 hxy).ne', mul_one, add_zero, add_sub_cancel] at key
  rwa [show x + t * (y - x) = s * x + t * y by linear_combination -x * hst,
    show 1 - t = s by linarith] at key

variable {X : Type*} [MetricSpace X] {U : Set X} {p : X} {σ : ℝ → ℝ → X} {a b c : ℝ}

/-- Geodesics `σ t` in `U` from `p`, for `t ∈ [a, b]`, parametrised by `[0, 1]` and continuous in
both variables. -/
structure IsGeodesicFamily (U : Set X) (p : X) (σ : ℝ → ℝ → X) (a b : ℝ) : Prop where
  /-- The family is continuous. -/
  continuousOn : ContinuousOn (fun k : ℝ × ℝ => σ k.1 k.2) (Icc a b ×ˢ Icc 0 1)
  /-- The geodesics lie in `U`. -/
  mem : ∀ t ∈ Icc a b, ∀ l ∈ Icc (0 : ℝ) 1, σ t l ∈ U
  /-- The geodesics start at `p`. -/
  apply_zero : ∀ t ∈ Icc a b, σ t 0 = p
  /-- The geodesics have constant speed. -/
  dist_eq : ∀ t ∈ Icc a b, ∀ l ∈ Icc (0 : ℝ) 1, ∀ l' ∈ Icc (0 : ℝ) 1,
    dist (σ t l) (σ t l') = |l - l'| * dist p (σ t 1)

/-- The curve has speed `c` near each time of `[a, b]`. -/
def HasLocalSpeed (α : ℝ → X) (a b c : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∃ δ > 0, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
    |u - t| < δ → |v - t| < δ → dist (α u) (α v) = c * |u - v|

namespace IsGeodesicFamily

variable (hσ : IsGeodesicFamily U p σ a b) (hU : ∀ x ∈ U, ∃ ρ > 0, IsCNBall x ρ)
include hσ

include hU in
/-- There is a scale at which the family stays in small balls with the midpoint inequality. -/
theorem exists_scale : ∃ δ > 0, ∀ t ∈ Icc a b, ∀ l ∈ Icc (0 : ℝ) 1, ∃ (x : X) (ρ : ℝ),
    IsCNBall x ρ ∧ ∀ t' ∈ Icc a b, ∀ l' ∈ Icc (0 : ℝ) 1,
      |t' - t| < δ → |l' - l| < δ → σ t' l' ∈ Metric.ball x (ρ / 3) := by
  set K := Icc a b ×ˢ Icc (0 : ℝ) 1
  have hnhds : ∀ k : K, ∃ (x : X) (ρ : ℝ) (V : Set (ℝ × ℝ)), IsCNBall x ρ ∧ IsOpen V ∧
      (k : ℝ × ℝ) ∈ V ∧ ∀ k' ∈ V ∩ K, σ k'.1 k'.2 ∈ Metric.ball x (ρ / 3) := fun ⟨k, hk⟩ => by
    obtain ⟨ρ, hρ, h⟩ := hU _ (hσ.mem k.1 hk.1 k.2 hk.2)
    obtain ⟨V, hV, hVK⟩ := continuousOn_iff'.1 hσ.continuousOn
      (Metric.ball (σ k.1 k.2) (ρ / 3)) Metric.isOpen_ball
    refine ⟨_, ρ, V, h, hV, ?_, fun k' hk' => (hVK.symm.subset hk').1⟩
    exact (hVK.subset ⟨Metric.mem_ball_self (div_pos hρ three_pos), hk⟩).1
  choose x ρ V h hV hmem hsub using hnhds
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc.prod isCompact_Icc) hV fun k hk => mem_iUnion.2 ⟨⟨k, hk⟩, hmem _⟩
  refine ⟨δ, hδ, fun t ht l hl => ?_⟩
  obtain ⟨i, hi⟩ := hball (t, l) ⟨ht, hl⟩
  refine ⟨x i, ρ i, h i, fun t' ht' l' hl' hdt hdl => hsub i (t', l') ⟨hi ?_, ht', hl'⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  exact max_lt hdt hdl

include hU in
/-- **Convexity of the squared length less the square of the parameter.** -/
theorem convexOn_sq_dist_sub (hα : HasLocalSpeed (fun t => σ t 1) a b c) :
    ConvexOn ℝ (Icc a b) fun t => dist p (σ t 1) ^ 2 - c ^ 2 * t ^ 2 := by
  have hcont : ContinuousOn (fun t => σ t 1) (Icc a b) :=
    hσ.continuousOn.comp (f := fun t => (t, (1 : ℝ))) (Continuous.continuousOn (by fun_prop))
      fun t ht => ⟨ht, right_mem_Icc.2 zero_le_one⟩
  refine convexOn_of_local_midpoint
    (((continuous_dist.comp_continuousOn (continuousOn_const.prodMk hcont)).pow 2).sub
      (Continuous.continuousOn (by fun_prop)))
    fun w hw => ?_
  obtain ⟨δ, hδ, hscale⟩ := hσ.exists_scale hU
  have hw' : w ∈ Icc a b := Ioo_subset_Icc_self hw
  obtain ⟨η, hη, hspeed⟩ := hα w hw'
  refine ⟨min δ η / 4, by positivity, fun h hh hha hhb => ?_⟩
  have hhδ : 4 * h ≤ δ := by linarith [hh.2, min_le_left δ η]
  have hhη : 4 * h ≤ η := by linarith [hh.2, min_le_right δ η]
  have hu : w - h ∈ Icc a b := ⟨hha, by linarith [hh.1, hw'.2]⟩
  have hv : w + h ∈ Icc a b := ⟨by linarith [hh.1, hw'.1], hhb⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0 : ℝ) < N := (div_pos one_pos hδ).trans hN
  set l : ℕ → ℝ := fun i => i / N with hl
  have hl01 : ∀ i ≤ N, l i ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨by positivity, (div_le_one hN0).2 (Nat.cast_le.2 hi)⟩
  have hstep : ∀ i, l (i + 1) - l i = 1 / N := fun i => by
    simp only [hl]
    push_cast
    ring
  set P : ℕ → X := fun i => σ (w - h) (l i)
  set Q : ℕ → X := fun i => σ (w + h) (l i)
  have hbox : ∀ i ≤ N, ∃ (x : X) (ρ : ℝ), IsCNBall x ρ ∧ ∀ j, j ≤ N → (j = i ∨ j = i + 1) →
      P j ∈ Metric.ball x (ρ / 3) ∧ Q j ∈ Metric.ball x (ρ / 3) := fun i hi => by
    obtain ⟨x, ρ, hx, hball⟩ := hscale w hw' (l i) (hl01 i hi)
    refine ⟨x, ρ, hx, fun j hj hji => ?_⟩
    have hd : |l j - l i| < δ := by
      rcases hji with rfl | rfl
      · simpa using hδ
      · rw [hstep, abs_of_pos (by positivity)]
        exact (one_div_lt hN0 hδ).2 hN
    constructor
    · exact hball _ hu _ (hl01 j hj) (by rw [abs_lt]; constructor <;> linarith [hh.1]) hd
    · exact hball _ hv _ (hl01 j hj) (by rw [abs_lt]; constructor <;> linarith [hh.1]) hd
  have hM : ∀ i, ∃ m, i ≤ N → IsMid (P i) (Q i) m := fun i => by
    by_cases hi : i ≤ N
    · obtain ⟨x, ρ, hx, hball⟩ := hbox i hi
      obtain ⟨m, hm⟩ := hx.exists_mid (hball i hi (Or.inl rfl)).1 (hball i hi (Or.inl rfl)).2
      exact ⟨m, fun _ => hm⟩
    · exact ⟨p, fun h => absurd h hi⟩
  choose M hM using hM
  have hend : M 0 = p ∧ M N = σ w 1 := by
    have hl0 : l 0 = 0 := by simp [hl]
    have hlN : l N = 1 := by simp [hl, hN0.ne']
    constructor
    · have h1 := (hM 0 (Nat.zero_le N)).1
      simp only [P, Q, hl0, hσ.apply_zero _ hu, hσ.apply_zero _ hv, dist_self] at h1
      exact (dist_eq_zero.1 (by linarith)).symm
    · obtain ⟨x, ρ, hx, hball⟩ := hbox N le_rfl
      obtain ⟨hPN, hQN⟩ := hball N le_rfl (Or.inl rfl)
      have hm := hM N le_rfl
      simp only [P, Q, hlN] at hPN hQN hm
      refine hx.mid_unique hm ?_ hPN hQN
      have e := fun (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxw : |x - w| ≤ h)
        (hyw : |y - w| ≤ h) => hspeed x hx y hy (by linarith [hh.1]) (by linarith [hh.1])
      have hww : |w - w| ≤ h := by simpa using hh.1.le
      have hwu : |w - h - w| ≤ h := by simp [abs_of_pos hh.1]
      have hwv : |w + h - w| ≤ h := by simp [abs_of_pos hh.1]
      dsimp only at e
      constructor
      · rw [e _ _ hu hw' hwu hww, e _ _ hu hv hwu hwv, show w - h - w = -h by ring,
          show w - h - (w + h) = -(2 * h) by ring, abs_neg, abs_neg, abs_of_pos hh.1,
          abs_of_pos (by linarith [hh.1] : (0 : ℝ) < 2 * h)]
        ring
      · rw [e _ _ hw' hv hww hwv, e _ _ hu hv hwu hwv, show w - (w + h) = -h by ring,
          show w - h - (w + h) = -(2 * h) by ring, abs_neg, abs_neg, abs_of_pos hh.1,
          abs_of_pos (by linarith [hh.1] : (0 : ℝ) < 2 * h)]
        ring
  set D : ℕ → ℝ := fun i => dist (P i) (Q i) with hD
  set Lu := dist p (σ (w - h) 1)
  set Lv := dist p (σ (w + h) 1)
  have hquad : ∀ i ∈ Finset.range N, dist (M i) (M (i + 1)) ^ 2 ≤
      (Lu ^ 2 + Lv ^ 2) / 2 / N ^ 2 - (D (i + 1) - D i) ^ 2 / 4 := fun i hi => by
    have hi' : i + 1 ≤ N := Finset.mem_range.1 hi
    have hi0 : i ≤ N := (Nat.le_succ i).trans hi'
    obtain ⟨x, ρ, hx, hball⟩ := hbox i hi0
    obtain ⟨h1, h2⟩ := hball i hi0 (Or.inl rfl)
    obtain ⟨h3, h4⟩ := hball (i + 1) hi' (Or.inr rfl)
    refine (hx.sq_dist_mid_mid_le (hM i hi0) (hM (i + 1) hi') h1 h2 h3 h4).trans_eq ?_
    simp only [P, Q, hD, hσ.dist_eq _ hu _ (hl01 i hi0) _ (hl01 (i + 1) hi'),
      hσ.dist_eq _ hv _ (hl01 i hi0) _ (hl01 (i + 1) hi')]
    rw [abs_sub_comm, hstep, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
    ring
  have htel : ∑ i ∈ Finset.range N, (D (i + 1) - D i) = c * (2 * h) := by
    rw [Finset.sum_range_sub]
    simp only [hD, P, Q, hl, CharP.cast_eq_zero, zero_div, div_self hN0.ne',
      hσ.apply_zero _ hu, hσ.apply_zero _ hv, dist_self, sub_zero]
    rw [hspeed _ hu _ hv (by rw [abs_lt]; constructor <;> linarith [hh.1])
      (by rw [abs_lt]; constructor <;> linarith [hh.1]), show w - h - (w + h) = -(2 * h) by ring,
      abs_neg, abs_of_pos (by linarith [hh.1] : (0 : ℝ) < 2 * h)]
  have hpath : dist p (σ w 1) ≤ ∑ i ∈ Finset.range N, dist (M i) (M (i + 1)) := by
    have := dist_le_range_sum_dist M N
    rwa [hend.1, hend.2] at this
  have cs1 := sq_sum_le_card_mul_sum_sq (s := Finset.range N)
    (f := fun i => dist (M i) (M (i + 1)))
  have cs2 := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun i => D (i + 1) - D i)
  rw [Finset.card_range] at cs1 cs2
  rw [htel] at cs2
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hquad) hN0.le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_div,
    mul_sub, show (N : ℝ) * ((N : ℝ) * ((Lu ^ 2 + Lv ^ 2) / 2 / N ^ 2)) = (Lu ^ 2 + Lv ^ 2) / 2 by
      field_simp] at hsum
  have hsq := pow_le_pow_left₀ dist_nonneg hpath 2
  linarith

end IsGeodesicFamily

end GarsideBaxter.CATZero
