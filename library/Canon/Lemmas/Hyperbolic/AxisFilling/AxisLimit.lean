/-
The developing map tends to the axis at the singular locus.
-/
import Canon.Lemmas.Hyperbolic.AxisFilling.Development

/-!
# The behaviour of the developing map at the locus

A small loop about the locus is a turn of the developing map through the positive cone angle.  Its
points are near each other, so up to turns their images are near each other, although two of them
have opposite directions.  Hence the images are near the axis.

## Main results

* `Hyperbolic.InfiniteCone.sinh_rad_mul_sin_le`: a bound of the distance from the axis.
* `Hyperbolic.AxisDevelopment.exists_near`: the developing map tends to the axis.
* `Hyperbolic.AxisDevelopment.exists_uniform_inverse`: inverses on balls of one radius.
-/

open Set Metric Topology Real unitInterval

noncomputable section

namespace Hyperbolic

open ConeModel InfiniteCone

/-- A point far from the axis is far from the points in other directions. -/
theorem InfiniteCone.sinh_rad_mul_sin_le (p q : InfiniteCone) {β : ℝ} (h0 : 0 ≤ β)
    (h : β ≤ gap p.ang q.ang) : sinh p.rad * sin β ≤ sinh (dist p q) := by
  have hp := sinh_nonneg_iff.2 p.rad_nonneg
  have hq := sinh_nonneg_iff.2 q.rad_nonneg
  have h1 : cylCosh 0 p.rad q.rad β ≤ cosh (dist p q) := by
    rw [cosh_dist, InfiniteCone.coshDist, cylCosh, cylCosh, cosh_zero, one_mul]
    have h2 := mul_le_mul_of_nonneg_left
      (cos_le_cos_of_nonneg_of_le_pi h0 (gap_le_pi _ _) h) (mul_nonneg hp hq)
    have h3 := mul_le_mul_of_nonneg_right (one_le_cosh (p.height - q.height))
      (mul_pos (cosh_pos p.rad) (cosh_pos q.rad)).le
    linarith
  have h2 : 1 + (sinh p.rad * sin β) ^ 2 ≤ cylCosh 0 p.rad q.rad β ^ 2 := by
    have h3 : cylCosh 0 p.rad q.rad β ^ 2 - (1 + (sinh p.rad * sin β) ^ 2) =
        (cosh p.rad * sinh q.rad - sinh p.rad * cosh q.rad * cos β) ^ 2 := by
      rw [cylCosh, cosh_zero, one_mul]
      have h4 := cosh_sq p.rad
      have h5 := cosh_sq q.rad
      linear_combination (cosh p.rad ^ 2 - sinh p.rad ^ 2 * cos β ^ 2) * h5 + h4 -
        sinh p.rad ^ 2 * sin_sq β
    nlinarith [sq_nonneg (cosh p.rad * sinh q.rad - sinh p.rad * cosh q.rad * cos β)]
  have h3 := one_le_cylCosh 0 p.rad_nonneg q.rad_nonneg β
  refine abs_le_of_sq_le_sq' ?_ (sinh_nonneg_iff.2 dist_nonneg) |>.2
  have h4 : cylCosh 0 p.rad q.rad β ^ 2 ≤ cosh (dist p q) ^ 2 := by gcongr
  have h5 := cosh_sq (dist p q)
  linarith

namespace AxisDevelopment

variable {Y : Type*} [MetricSpace Y] {Sing : Set Y} (D : AxisDevelopment Y Sing)

/-- The developing map is continuous. -/
theorem continuous_dev : Continuous D.dev := continuous_iff_continuousAt.2 fun p => by
  obtain ⟨U, hU, h⟩ := D.exists_dist_eq p
  have h1 : Filter.Tendsto (fun q => dist (D.proj q) (D.proj p)) (𝓝 p) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 D.continuous_proj.continuousAt
  refine tendsto_iff_dist_tendsto_zero.2 (h1.congr' ?_)
  filter_upwards [hU] with q hq using (h q hq p (mem_of_mem_nhds hU)).symm

/-- Neither the distance from the axis nor the height increases distances. -/
theorem abs_sub_le (hlen : IsLengthOff Sing) {p q : ℂ × ℝ} {r : ℝ}
    (hr : ball (D.proj p) r ⊆ range D.chart) (hpq : dist (D.proj p) (D.proj q) < r) :
    |(D.dev p).rad - (D.dev q).rad| ≤ dist (D.proj p) (D.proj q) ∧
      |(D.dev p).height - (D.dev q).height| ≤ dist (D.proj p) (D.proj q) := by
  have h1 : ∀ c > dist (D.proj p) (D.proj q), ∃ k : ℤ,
      dist (D.dev p) (shift (k * D.angle) (D.dev q)) < c := fun c hc => by
    obtain ⟨k, hk⟩ := D.exists_int_dist_le hlen hr (lt_min hc hpq) (min_le_right _ _)
    exact ⟨k, hk.trans_le (min_le_left _ _)⟩
  refine ⟨le_of_forall_gt fun c hc => ?_, le_of_forall_gt fun c hc => ?_⟩ <;>
    obtain ⟨k, hk⟩ := h1 c hc
  · have := abs_rad_sub_le_dist (D.dev p) (shift (k * D.angle) (D.dev q))
    rw [rad_shift] at this
    exact this.trans_lt hk
  · have := abs_height_sub_le_dist (D.dev p) (shift (k * D.angle) (D.dev q))
    rw [height_shift] at this
    exact this.trans_lt hk

/-- A point on a short loop about the locus goes near the axis. -/
theorem rad_mul_sin_le (hlen : IsLengthOff Sing) {p : ℂ × ℝ} {y : Y} {ε : ℝ}
    (hr : ball y (3 * ε) ⊆ range D.chart)
    (hc : ∀ θ : ℝ, dist (D.proj (p.1 + θ * Complex.I, p.2)) y < ε) :
    (D.dev p).rad * sin (min (D.angle / 2) (π / 2)) ≤ sinh (2 * ε) := by
  have hα := D.angle_pos
  have hβ : 0 ≤ min (D.angle / 2) (π / 2) := by positivity
  let q : ℝ → ℂ × ℝ := fun θ => (p.1 + θ * Complex.I, p.2)
  have hq0 : q 0 = p := by simp [q]
  have hdev : Continuous fun θ => D.dev (q θ) := D.continuous_dev.comp (by fun_prop)
  have hang : Continuous fun θ => (D.dev (q θ)).ang := continuous_iff_continuousAt.2 fun θ =>
    ContinuousAt.comp (f := fun θ => D.dev (q θ)) (continuousAt_ang (D.rad_pos _).ne')
      hdev.continuousAt
  have h2π : (D.dev (q (2 * π))).ang = (D.dev p).ang + D.angle := by
    have h1 : q (2 * π) = (p.1 + 2 * π * Complex.I, p.2) := by simp [q]
    rw [h1, D.dev_turn, ang_shift (D.rad_pos _).ne']
  obtain ⟨θ, hθ⟩ := mem_range_of_exists_le_of_exists_ge hang (c := (D.dev p).ang + D.angle / 2)
    ⟨0, by rw [hq0]; linarith⟩ ⟨2 * π, by rw [h2π]; linarith⟩
  replace hθ : (D.dev (q θ)).ang = (D.dev p).ang + D.angle / 2 := hθ
  have h1 : dist (D.proj p) y < ε := by
    have := hc 0
    rwa [← hq0]
  have h2 : dist (D.proj p) (D.proj (q θ)) < 2 * ε := by
    linarith [dist_triangle_right (D.proj p) (D.proj (q θ)) y, hc θ]
  obtain ⟨k, hk⟩ := D.exists_int_dist_le hlen ((ball_subset_ball' (by linarith)).trans hr) h2 le_rfl
  have h3 := InfiniteCone.sinh_rad_mul_sin_le (D.dev p) (shift (k * D.angle) (D.dev (q θ))) hβ (by
      rw [ang_shift (D.rad_pos _).ne', hθ, gap]
      refine min_le_min ?_ (by linarith [pi_pos])
      rw [show (D.dev p).ang - ((D.dev p).ang + D.angle / 2 + k * D.angle) =
        -(D.angle * (k + 1 / 2)) by ring, abs_neg, abs_mul, abs_of_pos hα]
      refine mul_le_mul_of_nonneg_left ?_ hα.le
      rcases le_or_gt 0 k with h | h
      · have : (0 : ℝ) ≤ k := by exact_mod_cast h
        exact le_abs.2 (Or.inl (by linarith))
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        exact le_abs.2 (Or.inr (by linarith)))
  have h4 : 0 ≤ sin (min (D.angle / 2) (π / 2)) :=
    sin_nonneg_of_nonneg_of_le_pi hβ ((min_le_right _ _).trans (by linarith [pi_pos]))
  calc _ ≤ sinh (D.dev p).rad * sin (min (D.angle / 2) (π / 2)) :=
        mul_le_mul_of_nonneg_right (self_le_sinh_iff.2 (D.rad_pos p).le) h4
    _ ≤ _ := h3
    _ ≤ _ := sinh_le_sinh.2 hk.le

/-- **The developing map tends to the axis at the locus.** -/
theorem exists_near (hlen : IsLengthOff Sing) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∀ p : ℂ × ℝ, exp p.1.re < c → |p.2 - s| < c →
      dist (D.proj p) (D.chart (0, s)) < r ∧ (D.dev p).rad < r := by
  have hα := D.angle_pos
  set κ := sin (min (D.angle / 2) (π / 2)) with hκ
  have hκ0 : 0 < κ := sin_pos_of_pos_of_lt_pi (by positivity)
    ((min_le_right _ _).trans_lt (by linarith [pi_pos]))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 D.isOpenEmbedding.isOpen_range _
    (mem_range_self (0, s))
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sinh (2 * ε) < r * κ := by
    refine (ContinuousAt.eventually_lt (f := fun ε : ℝ => sinh (2 * ε)) (by fun_prop)
      continuousAt_const ?_).filter_mono inf_le_left
    simpa using mul_pos hr hκ0
  have h0 : 0 < r₀ / 3 := by positivity
  obtain ⟨ε, h2, h3, h4⟩ := (h1.and (Ioo_mem_nhdsGT (lt_min hr h0))).exists
  obtain ⟨c, hc, h5⟩ := Metric.continuousAt_iff.1 (D.isOpenEmbedding.continuous.continuousAt
    (x := ((0 : ℂ), s))) ε h3
  have h6 : ∀ p : ℂ × ℝ, exp p.1.re < c → |p.2 - s| < c →
      dist (D.proj p) (D.chart (0, s)) < ε := fun p h6 h7 => h5 (by
    rw [Prod.dist_eq, dist_zero_right, Complex.norm_exp, Real.dist_eq]
    exact max_lt h6 h7)
  refine ⟨c, hc, fun p h7 h8 => ⟨(h6 p h7 h8).trans (h4.trans_le (min_le_left _ _)), ?_⟩⟩
  have h9 := D.rad_mul_sin_le hlen (p := p) (y := D.chart (0, s)) (ε := ε)
    ((ball_subset_ball (by linarith [h4.trans_le (min_le_right r (r₀ / 3))])).trans hball)
    fun θ => h6 _ (by simpa using h7) h8
  exact lt_of_mul_lt_mul_right (h9.trans_lt h2) hκ0.le

end AxisDevelopment

end Hyperbolic
