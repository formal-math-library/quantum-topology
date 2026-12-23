/-
The cone chart of a developing map about the singular locus.
-/
import Canon.Lemmas.Hyperbolic.AxisFilling.ConeCompletion
import Canon.Lemmas.Hyperbolic.AxisFilling.UniformInverse

/-!
# Filling in the axis

A complete space with a locus, hyperbolic off the locus, and with a developing map about a piece of
the locus for which a turn is a rotation through a positive angle, is near the points of this piece
a cone of that angle.

## Main result

* `Hyperbolic.AxisDevelopment.hasConeChart`
-/

open Set Metric Topology Real

noncomputable section

namespace Hyperbolic

open ConeModel InfiniteCone

namespace InfiniteCone

/-- The translation along the axis. -/
def raise (c : ℝ) : InfiniteCone ≃ᵢ InfiniteCone where
  toFun p := ⟨p.rad, p.ang, p.height + c, p.rad_nonneg, p.ang_eq_zero⟩
  invFun p := ⟨p.rad, p.ang, p.height - c, p.rad_nonneg, p.ang_eq_zero⟩
  left_inv p := by simp
  right_inv p := by simp
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    simp only [dist_def, InfiniteCone.coshDist, add_sub_add_right_eq_sub]

/-- Translations and rotations commute. -/
theorem raise_shift (c a : ℝ) (p : InfiniteCone) : raise c (shift a p) = shift a (raise c p) :=
  rfl

/-- The distance from the point of the axis at height zero. -/
theorem dist_axisPt_le (p : InfiniteCone) : dist p (axisPt 0) ≤ p.rad + |p.height| := by
  have h0 : 0 ≤ p.rad + |p.height| := add_nonneg p.rad_nonneg (abs_nonneg _)
  rw [← abs_of_nonneg (dist_nonneg (x := p)), ← abs_of_nonneg h0, ← cosh_le_cosh,
    cosh_dist_axisPt, sub_zero, cosh_add, cosh_abs]
  have := mul_nonneg (sinh_nonneg_iff.2 p.rad_nonneg) (sinh_nonneg_iff.2 (abs_nonneg p.height))
  linarith

/-- For angles differing by at most half a period no turn brings the points nearer. -/
theorem dist_le_dist_shift {α : ℝ} {p q : InfiniteCone} (hq : q.rad ≠ 0)
    (h : |p.ang - q.ang| ≤ α / 2) (k : ℤ) : dist p q ≤ dist p (shift (k * α) q) := by
  suffices h1 : cosh (dist p q) ≤ cosh (dist p (shift (k * α) q)) by
    rwa [cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h1
  rw [cosh_dist, cosh_dist, InfiniteCone.coshDist, InfiniteCone.coshDist, rad_shift, height_shift,
    ang_shift hq]
  refine cylCosh_le_cylCosh _ p.rad_nonneg q.rad_nonneg (gap_nonneg _ _)
    (min_le_min_right _ ?_) (gap_le_pi _ _)
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hα : 0 ≤ α := by linarith [abs_nonneg (p.ang - q.ang)]
    have h1 : α ≤ |k * α| := by
      rw [abs_mul, abs_of_nonneg hα]
      exact le_mul_of_one_le_left hα (by exact_mod_cast Int.one_le_abs hk)
    have h2 := abs_sub_abs_le_abs_sub (k * α) (p.ang - q.ang)
    rw [show p.ang - (q.ang + k * α) = -(k * α - (p.ang - q.ang)) by ring, abs_neg]
    linarith

end InfiniteCone

namespace AxisDevelopment

variable {Y : Type*} [MetricSpace Y] {Sing : Set Y} (D : AxisDevelopment Y Sing)

/-- The developing map followed by a translation along the axis. -/
def raise (c : ℝ) : AxisDevelopment Y Sing :=
  { D with
    dev := fun p => InfiniteCone.raise c (D.dev p)
    rad_pos := D.rad_pos
    dev_turn := fun w s => by rw [D.dev_turn, raise_shift]
    exists_dist_eq := fun p => by
      obtain ⟨U, hU, h⟩ := D.exists_dist_eq p
      exact ⟨U, hU, fun a ha b hb => by rw [IsometryEquiv.dist_eq, h a ha b hb]⟩ }

variable [CompleteSpace Y] (hlen : IsLengthOff Sing) (hs : ∀ x ∉ Sing, HasSmoothChart Y x)
include hlen hs

/-- The cone chart, for a developing map near the point of the axis at height zero. -/
theorem hasConeChart_of_height {s ρ c : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hK : ball (D.chart (0, s)) (40 * ρ) ⊆ D.chart '' closedBall (0, s) 1)
    (hnear : ∀ p : ℂ × ℝ, exp p.1.re < c → |p.2 - s| < c →
      dist (D.proj p) (D.chart (0, s)) < ρ / 8 ∧ (D.dev p).rad < ρ / 8) {p₀ : ℂ × ℝ}
    (hp₀ : exp p₀.1.re < c) (hp₀' : |p₀.2 - s| < c) (h₀ : (D.dev p₀).height = 0) :
    HasConeChart Y Sing D.angle (D.chart (0, s)) := by
  have hα := D.angle_pos
  have hc : 0 < c := (exp_pos _).trans hp₀
  have hloc := D.isLocalHomeomorph_dev hs
  set y := D.chart (0, s) with hy
  have hrange : ball y (40 * ρ) ⊆ range D.chart := hK.trans (image_subset_range _ _)
  let S : Set (ℂ × ℝ) := {p | exp p.1.re < c ∧ |p.2 - s| < c}
  have hS : IsPreconnected S := by
    have h1 : S = {z : ℂ | z.re < log c} ×ˢ ball s c := by
      ext p
      simp only [S, mem_ofPred, mem_prod, mem_ball, Real.dist_eq, lt_log_iff_exp_lt hc]
    rw [h1]
    exact ((convex_halfSpace_re_lt _).prod (convex_ball _ _)).isPreconnected
  have hmem : ∀ p ∈ S, D.dev p ∈ punctured (ρ / 2) := fun p hp => by
    refine ⟨(dist_axisPt_le _).trans_lt ?_, D.rad_pos p⟩
    have h1 := hnear p hp.1 hp.2
    have h2 := hnear p₀ hp₀ hp₀'
    have h3 : dist (D.proj p) (D.proj p₀) < ρ / 4 := by
      linarith [dist_triangle_right (D.proj p) (D.proj p₀) y]
    have h4 := (D.abs_sub_le hlen (r := ρ) ((ball_subset_ball' (by linarith)).trans hrange)
      (by linarith)).2.trans_lt h3
    rw [h₀, sub_zero] at h4
    linarith
  have hsub : punctured (ρ / 2) ⊆ punctured ρ := fun v hv =>
    ⟨ball_subset_ball (half_le_self hρ.le) hv.1, hv.2⟩
  have hcl : closedBall (D.proj p₀) (12 * ρ) ⊆ D.chart '' closedBall (0, s) 1 :=
    fun x hx => hK <| by
      have h1 := mem_closedBall.1 hx
      rw [mem_ball]
      linarith [dist_triangle x (D.proj p₀) y, (hnear p₀ hp₀ hp₀').1]
  obtain ⟨σ, h1, h2, h3⟩ := exists_section hloc
    (fun r hr => D.exists_uniform_inverse hlen hs s hr) hρ1 (hsub (hmem p₀ ⟨hp₀, hp₀'⟩)) hcl
  have hsh : ∀ v ∈ punctured ρ, ∀ a : ℝ, shift a v ∈ punctured ρ := fun v hv a =>
    ⟨by rw [mem_ball, dist_shift_axisPt]; exact hv.1, by rw [mem_ofPred, rad_shift]; exact hv.2⟩
  have hid : EqOn (fun p => σ (D.dev p)) id S :=
    (T2Space.isSeparatedMap D.dev).eqOn_of_comp_eqOn hloc.isLocallyInjective hS
      (h1.comp D.continuous_dev.continuousOn fun p hp => hsub (hmem p hp)) continuousOn_id
      (fun p hp => (h3 _ (hsub (hmem p hp))).1) (a := p₀) ⟨hp₀, hp₀'⟩ h2
  have hturn : ∀ k : ℤ, EqOn (fun v => σ (shift (k * D.angle) v)) (fun v => turn k (σ v))
      (punctured ρ) := fun k =>
    (T2Space.isSeparatedMap D.dev).eqOn_of_comp_eqOn hloc.isLocallyInjective
      (isPreconnected_punctured hρ)
      (h1.comp (shift (k * D.angle)).continuous.continuousOn fun v hv => hsh v hv _)
      (Continuous.comp_continuousOn (g := turn k) (by unfold turn; fun_prop) h1)
      (fun v hv => by
        rw [Function.comp_apply, Function.comp_apply, (h3 _ (hsh v hv _)).1, D.dev_turn_int,
          (h3 v hv).1]) (hsub (hmem p₀ ⟨hp₀, hp₀'⟩)) (by
        have h4 : turn k p₀ ∈ S := ⟨by simpa [turn] using hp₀, hp₀'⟩
        rw [← D.dev_turn_int, h2]
        exact hid h4)
  have hball : ∀ v ∈ punctured ρ, ball (D.proj (σ v)) (2 * ρ) ⊆ range D.chart := fun v hv =>
    (ball_subset_ball' (by
      linarith [dist_triangle (D.proj (σ v)) (D.proj p₀) y, (h3 v hv).2,
        (hnear p₀ hp₀ hp₀').1])).trans hrange
  refine hasConeChart_of_fold hα hρ (fold := fun v => D.proj (σ v)) (fun v _ => D.proj_notMem _)
    (fun v hv k => D.proj_eq_iff.2 ⟨k, hturn k hv⟩) (fun v hv w hw hvw => ?_) (fun x hx => ?_) ?_
    ((D.mem_sing_iff _).2 rfl)
  · have hle : dist (D.proj (σ v)) (D.proj (σ w)) ≤ dist v w := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨a, ha1, ha2⟩ := exists_path_punctured hρ hv hw hδ
      have h4 := D.eVariationOn_dev ⟨fun t => σ (a t), h1.comp_continuous a.continuous ha1⟩
      have h5 := eVariationOn.edist_le (fun t => D.proj (σ (a t))) (mem_univ 0) (mem_univ 1)
      have h6 : (fun t => D.dev (σ (a t))) = a := funext fun t => (h3 _ (ha1 t)).1
      rw [a.source, a.target] at h5
      have h7 := h5.trans (h4.symm.trans_le ((congrArg (eVariationOn · univ) h6).trans_le ha2))
      rwa [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg hδ.le,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h7
    refine hle.antisymm (le_of_forall_gt fun d hd => ?_)
    have h4 : dist v w < 2 * ρ := by
      linarith [dist_triangle_right v w (axisPt 0), mem_ball.1 hv.1, mem_ball.1 hw.1]
    obtain ⟨k, hk⟩ := D.exists_int_dist_le hlen (hball v hv) (lt_min hd (hle.trans_lt h4))
      (min_le_right _ _)
    rw [(h3 v hv).1, (h3 w hw).1] at hk
    exact (dist_le_dist_shift hw.2.ne' hvw k).trans_lt (hk.trans_le (min_le_left _ _))
  · by_cases h : ∃ v ∈ punctured ρ, dist (D.proj (σ v)) x < ρ
    · obtain ⟨v, hv, hvx⟩ := h
      obtain ⟨⟨z, s'⟩, rfl⟩ := hball v hv (by
        rw [mem_ball, dist_comm]
        linarith)
      have hz : z ≠ 0 := fun h => hx ((D.mem_sing_iff _).2 h)
      have hzp : D.proj (Complex.log z, s') = D.chart (z, s') := by
        rw [proj, Complex.exp_log hz]
      refine ⟨min ρ (D.dev (Complex.log z, s')).rad, lt_min hρ (D.rad_pos _), fun v hv => ?_⟩
      rcases le_or_gt ρ (dist (D.proj (σ v)) (D.chart (z, s'))) with h4 | h4
      · linarith [min_le_left ρ (D.dev (Complex.log z, s')).rad, v.rad_nonneg]
      · rw [← hzp] at h4 ⊢
        have h5 := (D.abs_sub_le hlen (hball v hv) (h4.trans (by linarith))).1
        rw [(h3 v hv).1, abs_sub_comm] at h5
        linarith [min_le_right ρ (D.dev (Complex.log z, s')).rad, le_abs_self
          ((D.dev (Complex.log z, s')).rad - v.rad)]
    · push Not at h
      exact ⟨ρ, hρ, fun v hv => (h v hv).trans (le_add_of_nonneg_left v.rad_nonneg)⟩
  · filter_upwards [D.isOpenEmbedding.isOpenMap.image_mem_nhds (ball_mem_nhds ((0 : ℂ), s) hc)]
    rintro _ ⟨⟨z, s'⟩, hz, rfl⟩
    rw [mem_ball, Prod.dist_eq, dist_zero_right, Real.dist_eq, max_lt_iff] at hz
    refine ⟨D.chart_mem_closure _, fun h => ?_⟩
    have hz0 : z ≠ 0 := fun h' => h ((D.mem_sing_iff _).2 h')
    have h4 : ((Complex.log z, s') : ℂ × ℝ) ∈ S := by
      refine ⟨?_, hz.2⟩
      rw [Complex.log_re, exp_log (norm_pos_iff.2 hz0)]
      exact hz.1
    refine ⟨_, hmem _ h4, ?_⟩
    rw [show σ (D.dev (Complex.log z, s')) = (Complex.log z, s') from hid h4, proj,
      Complex.exp_log hz0]

/-- **The cone chart about the axis.** -/
theorem hasConeChart (s : ℝ) : HasConeChart Y Sing D.angle (D.chart (0, s)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (D.isOpenEmbedding.isOpenMap.image_mem_nhds (closedBall_mem_nhds ((0 : ℂ), s) one_pos))
  have hρ : 0 < min 1 (r / 40) := lt_min one_pos (by positivity)
  obtain ⟨c, hc, hnear⟩ := D.exists_near hlen s (r := min 1 (r / 40) / 8) (by positivity)
  have hp : exp (((log (c / 2) : ℝ) : ℂ), s).1.re < c := by
    rw [Complex.ofReal_re, exp_log (half_pos hc)]
    exact half_lt_self hc
  exact (D.raise (-(D.dev ((log (c / 2) : ℝ), s)).height)).hasConeChart_of_height hlen hs hρ
    (min_le_left _ _) ((ball_subset_ball (by linarith [min_le_right 1 (r / 40)])).trans hball) hnear
    hp (by simpa using hc) (add_neg_cancel _)

end AxisDevelopment

end Hyperbolic
