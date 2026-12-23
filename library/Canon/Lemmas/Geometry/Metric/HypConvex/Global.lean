/-
The global comparison with the hyperbolic plane.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.CartanHadamard
import Canon.Lemmas.Geometry.Metric.HypConvex.Gluing

/-!
# Globalisation of hyperbolic convexity

A complete simply connected length space with hyperbolically convex balls is one convex ball
around each of its points, of every radius: its triangles are no thicker than those of the
hyperbolic plane.  The proof cuts a thin triangle into slices and glues them.

## Main results

* `HypConvex.below_global`: the distance from any point is hyperbolically convex on segments.
* `HypConvex.isHypBall_global`: every ball is hyperbolically convex.
-/

open Real Set Metric

namespace HypConvex

variable {X : Type*} [MetricSpace X] {z p q : X} {c : ℝ → X}

/-- Reversing a segment keeps the comparison. -/
theorem Below.reverse {L : ℝ} (h : Below z c L) : Below z (fun t => c (1 - t)) L := fun t ht => by
  have := h (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  simp only [sub_zero, sub_self, sub_sub_cancel] at this ⊢
  linarith

/-- A continuous function below its hyperbolic midpoint means lies below its interpolation. -/
theorem le_sinh_interp_of_midpoint {f : ℝ → ℝ} {L : ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hmid : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ h > 0, t - h ∈ Icc (0 : ℝ) 1 ∧ t + h ∈ Icc (0 : ℝ) 1 ∧
      2 * cosh (h * L) * f t ≤ f (t - h) + f (t + h)) (hL : 0 ≤ L) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    f t * sinh L ≤ sinh ((1 - t) * L) * f 0 + sinh (t * L) * f 1 := by
  set u : ℝ → ℝ := fun s => sinh ((1 - s) * L) * f 0 + sinh (s * L) * f 1 with hu
  have h := nonpos_of_midpoint (g := fun s => f s * sinh L - u s)
    ((hf.mul continuousOn_const).sub (Continuous.continuousOn (by simp only [hu]; fun_prop)))
    (le_of_eq (by simp [hu]; ring)) (le_of_eq (by simp [hu]; ring)) (fun s hs hpos => ?_) ht
  · simp only [hu] at h
    linarith
  obtain ⟨d, hd, hl, hr, hle⟩ := hmid s hs
  refine ⟨d, hd, hl, hr, ?_⟩
  have e : u (s - d) + u (s + d) = 2 * cosh (d * L) * u s := by
    simp only [hu]
    rw [show (1 - (s - d)) * L = (1 - s) * L + d * L by ring,
      show (1 - (s + d)) * L = (1 - s) * L - d * L by ring,
      show (s - d) * L = s * L - d * L by ring, show (s + d) * L = s * L + d * L by ring,
      sinh_add, sinh_sub, sinh_add, sinh_sub]
    ring
  have h1 := mul_le_mul_of_nonneg_right hle (sinh_nonneg_iff.2 hL)
  have h2 := mul_le_mul_of_nonneg_right (one_le_cosh (d * L)) hpos.le
  linarith

variable (hloc : ∀ x : X, ∃ r, IsHypBall x r) (hlen : IsLengthMetric X) [CompleteSpace X]
  [SimplyConnectedSpace X]
include hloc hlen

/-- **Patchwork**: the distance from a point is hyperbolically convex along every segment. -/
theorem below_global (z : X) (hc : IsSegment c p q) : Below z c (dist p q) := by
  refine fun t ht => le_sinh_interp_of_midpoint (f := fun s => cosh (dist z (c s)))
    (continuous_cosh.comp_continuousOn
      (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hc.continuousOn)))
    (fun t₀ ht₀ => ?_) dist_nonneg ht
  set L := dist p q with hL
  set G := fun x => (GeoFrom.toEnd (p := z) hloc x).toFun with hG
  have hGseg : ∀ x, IsSegment (G x) z x := fun x =>
    (GeoFrom.toEnd (p := z) hloc x).isGeoOn.isSegment_global hloc hlen (GeoFrom.toFun_zero _)
      ((GeoFrom.toFun_one _).trans (GeoFrom.endPt_toEnd hloc x))
  obtain ⟨ρ₁, hρ₁, hmove⟩ := GeoFrom.exists_toEnd_isometric (p := z) hloc (c t₀)
  obtain ⟨ρ, hρ, hball⟩ := exists_uniform_isHypBall hloc
    (isCompact_Icc.image_of_continuousOn (hGseg (c t₀)).continuousOn)
  set ε := min ρ₁ (ρ / 8) with hε
  have hε0 : 0 < ε := lt_min hρ₁ (by positivity)
  set h := min (min t₀ (1 - t₀)) (ε / (L + 1)) with hh
  have hh0 : 0 < h := lt_min (lt_min ht₀.1 (sub_pos.2 ht₀.2)) (div_pos hε0 (by positivity))
  have hh1 : h ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hh2 : h ≤ 1 - t₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hl : t₀ - h ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hh1, by linarith [ht₀.2]⟩
  have hr : t₀ + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀.1], by linarith⟩
  refine ⟨h, hh0, hl, hr, ?_⟩
  have hhL : h * L < ε := by
    have h3 : h ≤ ε / (L + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  have hdist : ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| ≤ h → dist (c t) (c t₀) < ε := fun t ht htt => by
    rw [hc.dist_eq t ht t₀ (Ioo_subset_Icc_self ht₀)]
    exact (mul_le_mul_of_nonneg_right htt dist_nonneg).trans_lt hhL
  have hcl := hdist _ hl (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh0])
  have hcr := hdist _ hr (by rw [add_sub_cancel_left, abs_of_pos hh0])
  obtain ⟨N, hN⟩ := exists_nat_gt (dist z (c t₀) / (ρ / 8))
  have hN0 : (0 : ℝ) < N := (div_nonneg dist_nonneg (by positivity)).trans_lt hN
  set u : ℕ → ℝ := fun k => k / N with hu
  have hu01 : ∀ k ≤ N, u k ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hk)⟩
  have hclose : ∀ x, dist x (c t₀) < ε → ∀ k ≤ N,
      dist (G x (u k)) (G (c t₀) (u k)) < ρ / 8 := fun x hx k hk => by
    refine ((hmove x (mem_ball.2 (hx.trans_le (min_le_left _ _))) _ (mem_ball_self hρ₁)).2 _
      (hu01 k hk)).trans_lt ?_
    exact (mul_le_of_le_one_left dist_nonneg (hu01 k hk).2).trans_lt
      (hx.trans_le (min_le_right _ _))
  have hstep : ∀ k, k + 1 ≤ N → dist (G (c t₀) (u (k + 1))) (G (c t₀) (u k)) < ρ / 8 :=
    fun k hk => by
      rw [(hGseg _).dist_eq _ (hu01 _ hk) _ (hu01 _ (by omega)),
        show u (k + 1) - u k = 1 / N by simp only [hu]; push_cast; ring,
        abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul, div_lt_iff₀ hN0]
      rw [div_lt_iff₀ (by positivity)] at hN
      linarith
  suffices key : ∀ k ≤ N, ∀ e, IsSegment e (G (c (t₀ - h)) (u k)) (G (c (t₀ + h)) (u k)) →
      Below z e (dist (G (c (t₀ - h)) (u k)) (G (c (t₀ + h)) (u k))) by
    have hpart := hc.part hl hr
    have huN : u N = 1 := div_self hN0.ne'
    have e0 := key N le_rfl (fun s => c (t₀ - h + s * (t₀ + h - (t₀ - h))))
      (by rw [huN, (hGseg _).one, (hGseg _).one]; exact hpart)
    rw [huN, (hGseg _).one, (hGseg _).one] at e0
    have := e0.half hpart
    rw [show t₀ - h + 1 / 2 * (t₀ + h - (t₀ - h)) = t₀ by ring, hc.dist_eq _ hl _ hr,
      show t₀ - h - (t₀ + h) = -(2 * h) by ring, abs_neg, abs_of_pos (by positivity), ← hL,
      show 2 * h * L / 2 = h * L by ring] at this
    exact this
  intro k
  induction k with
  | zero =>
    intro _ e _ s _
    simp [hu, (hGseg _).zero]
  | succ k ih =>
    intro hk e he
    set a := G (c (t₀ - h)) (u k)
    set b := G (c (t₀ + h)) (u k)
    set a' := G (c (t₀ - h)) (u (k + 1))
    set b' := G (c (t₀ + h)) (u (k + 1))
    have hB := hball _ (mem_image_of_mem (G (c t₀)) (hu01 k (by omega)))
    have hmem : a ∈ ball (G (c t₀) (u k)) (ρ / 2) ∧ b ∈ ball (G (c t₀) (u k)) (ρ / 2) ∧
        a' ∈ ball (G (c t₀) (u k)) (ρ / 2) ∧ b' ∈ ball (G (c t₀) (u k)) (ρ / 2) := by
      have h1 := hclose _ hcl k (by omega)
      have h2 := hclose _ hcr k (by omega)
      have h3 := hclose _ hcl (k + 1) hk
      have h4 := hclose _ hcr (k + 1) hk
      have h5 := hstep k hk
      refine ⟨mem_ball.2 ?_, mem_ball.2 ?_, mem_ball.2 ?_, mem_ball.2 ?_⟩
      · linarith
      · linarith
      · linarith [dist_triangle a' (G (c t₀) (u (k + 1))) (G (c t₀) (u k))]
      · linarith [dist_triangle b' (G (c t₀) (u (k + 1))) (G (c t₀) (u k))]
    obtain ⟨ha, hb, ha', hb'⟩ := hmem
    have hbetween : ∀ x : X, dist z (G x (u (k + 1))) =
        dist z (G x (u k)) + dist (G x (u k)) (G x (u (k + 1))) := fun x => by
      have hk' : u k ≤ u (k + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast k.le_succ) hN0.le
      rw [(hGseg x).dist_left (hu01 _ hk), (hGseg x).dist_left (hu01 _ (by omega)),
        (hGseg x).dist_eq _ (hu01 _ (by omega)) _ (hu01 _ hk), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hk')]
      ring
    obtain ⟨e₀, he₀⟩ := exists_isSegment hloc hlen a b
    obtain ⟨g, hg⟩ := exists_isSegment hloc hlen a b'
    have hge := hB.below_glue he₀ hg (he₀.mapsTo_of_mem_half ha hb) (hg.mapsTo_of_mem_half ha hb')
      (hbetween _) (ih (by omega) e₀ he₀)
    have hge' := hge.reverse
    rw [dist_comm] at hge'
    have hfin := (hB.below_glue hg.reverse he.reverse (hg.reverse.mapsTo_of_mem_half hb' ha)
      (he.reverse.mapsTo_of_mem_half hb' ha') (hbetween _) hge').reverse
    simp only [sub_sub_cancel] at hfin
    rwa [dist_comm] at hfin

/-- **Global comparison**: all balls are hyperbolically convex. -/
theorem isHypBall_global (x : X) {r : ℝ} (hr : 0 < r) : IsHypBall x r where
  pos := hr
  segment p hp q hq := by
    obtain ⟨c, hc⟩ := exists_isSegment hloc hlen p q
    refine ⟨c, hc, fun t ht => ?_⟩
    rw [mem_ball, dist_comm]
    exact ((below_global hloc hlen x hc).dist_le_max hc ht).trans_lt
      (max_lt (by rwa [dist_comm]) (by rwa [dist_comm]))
  below hc _ _ := below_global hloc hlen _ hc

end HypConvex
