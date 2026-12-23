/-
From the holonomy of a turn to the cone of infinite angle.
-/
import Canon.Lemmas.Hyperbolic.AxisFilling.ConeChart

/-!
# Developing maps with a rotation as holonomy

Let a developing map to hyperbolic space miss the vertical geodesic, and let the logarithm of its
complex coordinate grow by `2πia` in a turn, for `a ≠ 0`.  In polar coordinates about the geodesic
it is a developing map to the cone of infinite angle for which a turn is the rotation through
`2π|a|`.

## Main result

* `Hyperbolic.exists_axisDevelopment`
-/

open Set Metric Topology Real

noncomputable section

namespace Hyperbolic

open ConeModel InfiniteCone

/-- The point of the cone of infinite angle over a point of hyperbolic space, with a given angle. -/
def InfiniteCone.over (P : UpperHalfSpace) (x : ℝ) : InfiniteCone :=
  ofPolar (arsinh (‖P.z‖ / P.t)) x (log (P.t * cosh (arsinh (‖P.z‖ / P.t))))
    (arsinh_nonneg_iff.2 (div_nonneg (norm_nonneg _) P.t_pos.le))

/-- The polar coordinates of a point off the vertical geodesic. -/
theorem fermiPolar_eq {P : UpperHalfSpace} {w : ℂ} (h : P.z = Complex.exp w) :
    fermiPolar (arsinh (‖P.z‖ / P.t)) w.im (log (P.t * cosh (arsinh (‖P.z‖ / P.t)))) = P := by
  have h1 : exp (log (P.t * cosh (arsinh (‖P.z‖ / P.t)))) = P.t * cosh (arsinh (‖P.z‖ / P.t)) :=
    exp_log (mul_pos P.t_pos (cosh_pos _))
  refine UpperHalfSpace.ext ?_ ?_
  · have h2 : exp w.re = ‖P.z‖ := by rw [h, Complex.norm_exp]
    rw [fermiPolar_z, h1, tanh_eq_sinh_div_cosh, sinh_arsinh, mul_assoc,
      mul_div_cancel₀ _ (cosh_pos _).ne', mul_div_cancel₀ _ P.t_pos.ne', ← h2, Complex.ofReal_exp,
      ← Complex.exp_add, Complex.re_add_im, h]
  · rw [fermiPolar_t, h1, mul_div_cancel_right₀ _ (cosh_pos _).ne']

/-- For angles at most `π` apart the distance over two points is their distance. -/
theorem InfiniteCone.dist_over {P Q : UpperHalfSpace} {w w' : ℂ} (hP : P.z = Complex.exp w)
    (hQ : Q.z = Complex.exp w') (h : |w.im - w'.im| ≤ π) {ε : ℝ} (hε : |ε| = 1) :
    dist (over P (ε * w.im)) (over Q (ε * w'.im)) = dist P Q := by
  have h1 : gap (ε * w.im) (ε * w'.im) = |w.im - w'.im| := by
    rw [gap, ← mul_sub, abs_mul, hε, one_mul, min_eq_left h]
  refine eq_of_cosh_dist_eq dist_nonneg dist_nonneg ?_
  conv_rhs => rw [← fermiPolar_eq hP, ← fermiPolar_eq hQ, cosh_dist_fermiPolar]
  rw [over, over, cosh_dist_ofPolar, h1, cylCosh, cylCosh, cos_abs]

/-- **From the holonomy to the cone of infinite angle.** -/
theorem exists_axisDevelopment {Y : Type*} [MetricSpace Y] {Sing : Set Y} {chart : ℂ × ℝ → Y}
    (hc : IsOpenEmbedding chart) (hS : ∀ v, chart v ∈ Sing ↔ v.1 = 0)
    {dev : ℂ × ℝ → UpperHalfSpace} (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U,
      dist (dev q) (dev q') = dist (chart (Complex.exp q.1, q.2)) (chart (Complex.exp q'.1, q'.2)))
    {a : ℝ} (ha : a ≠ 0) {ζ : ℂ × ℝ → ℂ} (hζ : Continuous ζ)
    (hz : ∀ p, (dev p).z = Complex.exp (ζ p))
    (hturn : ∀ w s, ζ (w + 2 * π * Complex.I, s) = ζ (w, s) + 2 * π * a * Complex.I)
    (ht : ∀ w s, (dev (w + 2 * π * Complex.I, s)).t = (dev (w, s)).t) :
    ∃ D : AxisDevelopment Y Sing, D.chart = chart ∧ D.angle = 2 * π * |a| := by
  obtain ⟨ε, hε, hεa⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ε * a = |a| :=
    ⟨a / |a|, by rw [abs_div, abs_abs, div_self (abs_ne_zero.2 ha)], by
      rw [div_mul_eq_mul_div, ← abs_mul_abs_self a, mul_div_cancel_right₀ _ (abs_ne_zero.2 ha)]⟩
  have hrad : ∀ p, 0 < arsinh (‖(dev p).z‖ / (dev p).t) := fun p => by
    refine arsinh_pos_iff.2 (div_pos (norm_pos_iff.2 ?_) (dev p).t_pos)
    rw [hz]
    exact Complex.exp_ne_zero _
  refine ⟨⟨chart, 2 * π * |a|, fun p => over (dev p) (ε * (ζ p).im), hc, hS, by positivity,
    hrad, fun w s => ?_, fun p => ?_⟩, rfl, rfl⟩
  · have h1 : ‖(dev (w + 2 * π * Complex.I, s)).z‖ = ‖(dev (w, s)).z‖ := by
      rw [hz, hz, Complex.norm_exp, Complex.norm_exp, hturn]
      simp
    have h2 : ε * (ζ (w + 2 * π * Complex.I, s)).im = ε * (ζ (w, s)).im + 2 * π * |a| := by
      rw [hturn, ← hεa]
      simp
      ring
    rw [shift_apply]
    simp only [over, h1, ht, h2]
    simp only [ofPolar, if_neg (hrad (w, s)).ne']
  · obtain ⟨U, hU, h⟩ := hdev p
    refine ⟨U ∩ {q | |(ζ q).im - (ζ p).im| < π / 2}, Filter.inter_mem hU ?_, fun q hq q' hq' => ?_⟩
    · refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
      simpa using pi_pos
    · rw [dist_over (hz q) (hz q') ?_ hε, h q hq.1 q' hq'.1]
      have h1 := hq.2
      have h2 := hq'.2
      rw [mem_ofPred] at h1 h2
      rw [abs_sub_comm] at h2
      linarith [abs_sub_le (ζ q).im (ζ p).im (ζ q').im]

end Hyperbolic
