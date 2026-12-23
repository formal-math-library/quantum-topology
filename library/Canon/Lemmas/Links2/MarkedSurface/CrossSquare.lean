import Canon.MarkedSurface.CurveDiagram
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Stretching the plane along the rays

The smoothings of a cross in the plane are drawn in the square with the corners `±1` and `±i`.  The
homeomorphism `squeeze` of the plane keeps the rays from the origin.  It maps the square of half
that size onto this square, and a larger one into a given neighbourhood of it.

## Main definitions

* `Published2.CrossSquare.size z`: the number `|re z| + |im z|`.
* `Published2.CrossSquare.squeeze`: the homeomorphism.
-/

namespace Published2.CrossSquare

open _root_.MarkedSurface (cross smoothing)

/-- The size of a complex number, for which the discs are the squares with their corners on the
axes. -/
def size (z : ℂ) : ℝ := |z.re| + |z.im|

/-- The size is continuous. -/
theorem continuous_size : Continuous size :=
  (continuous_abs.comp Complex.continuous_re).add (continuous_abs.comp Complex.continuous_im)

/-- The size is not negative. -/
theorem size_nonneg (z : ℂ) : 0 ≤ size z := add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Sizes under a stretching. -/
theorem size_smul {c : ℝ} (hc : 0 ≤ c) (z : ℂ) : size (c • z) = c * size z := by
  simp [size, abs_mul, abs_of_nonneg hc, mul_add]

/-- The factor by which the numbers of size `t` are stretched. -/
noncomputable def factor (δ t : ℝ) : ℝ := δ + (1 - δ / 2) / max t (1 / 2)

/-- The factor of the inverse stretching. -/
noncomputable def factor' (δ s : ℝ) : ℝ := 1 / δ + (1 / 2 - 1 / δ) / max s 1

/-- The factor is positive. -/
theorem factor_pos {δ : ℝ} (hδ : 0 < δ) (h2 : δ ≤ 2) (t : ℝ) : 0 < factor δ t :=
  add_pos_of_pos_of_nonneg hδ (div_nonneg (by linarith) (le_max_of_le_right (by norm_num)))

/-- The new size of a number of size at least `1 / 2`. -/
theorem factor_mul {δ t : ℝ} (ht : 1 / 2 ≤ t) :
    factor δ t * t = 1 + δ * (t - 1 / 2) := by
  have : t ≠ 0 := by linarith
  rw [factor, max_eq_left ht]
  field_simp
  ring

/-- The numbers of size at most `1 / 2` are doubled. -/
theorem factor_of_le {δ t : ℝ} (ht : t ≤ 1 / 2) : factor δ t = 2 := by
  rw [factor, max_eq_right ht]
  ring

/-- The second stretching undoes the first. -/
theorem factor'_mul_factor {δ : ℝ} (hδ : 0 < δ) {t : ℝ} :
    factor' δ (factor δ t * t) * factor δ t = 1 := by
  rcases le_total t (1 / 2) with h | h
  · rw [factor_of_le h, factor', max_eq_right (by linarith)]
    ring
  · have h0 : 0 < t := by linarith
    have h1 : 0 ≤ δ * (t - 1 / 2) := mul_nonneg hδ.le (by linarith)
    have h3 : factor δ t = (1 + δ * (t - 1 / 2)) / t := by
      rw [eq_div_iff h0.ne', factor_mul h]
    rw [factor_mul h, factor', max_eq_left (by linarith), h3]
    obtain ⟨u, hu⟩ : ∃ u, u = 1 + δ * (t - 1 / 2) := ⟨_, rfl⟩
    have hu0 : u ≠ 0 := by linarith
    rw [← hu]
    field_simp
    rw [hu]
    ring

/-- The first stretching undoes the second. -/
theorem factor_mul_factor' {δ : ℝ} (hδ : 0 < δ) {s : ℝ} :
    factor δ (factor' δ s * s) * factor' δ s = 1 := by
  rcases le_total s 1 with h | h
  · have h1 : factor' δ s = 1 / 2 := by
      rw [factor', max_eq_right h]
      ring
    rw [h1, factor_of_le (by linarith)]
    norm_num
  · have h0 : 0 < s := by linarith
    have h1 : factor' δ s * s = 1 / 2 + (s - 1) / δ := by
      rw [factor', max_eq_left h]
      field_simp
      ring
    have h3 : 0 ≤ (s - 1) / δ := div_nonneg (by linarith) hδ.le
    have h4 := factor_mul (δ := δ) (t := factor' δ s * s) (by rw [h1]; linarith)
    have h5 : factor δ (factor' δ s * s) * (factor' δ s * s) = s := by
      rw [h4, h1]
      field_simp
      ring
    have h6 : factor δ (factor' δ s * s) * factor' δ s * s = 1 * s := by
      rw [mul_assoc, h5, one_mul]
    exact mul_right_cancel₀ h0.ne' h6

/-- The homeomorphism of the plane that doubles the numbers of size at most `1 / 2` and pushes the
others towards the numbers of size `1`, along the rays from the origin. -/
noncomputable def squeeze {δ : ℝ} (hδ : 0 < δ) (h2 : δ ≤ 2) : ℂ ≃ₜ ℂ where
  toFun z := factor δ (size z) • z
  invFun w := factor' δ (size w) • w
  left_inv z := by
    dsimp only
    rw [size_smul (factor_pos hδ h2 _).le, smul_smul, factor'_mul_factor hδ, one_smul]
  right_inv w := by
    have h0 : 0 ≤ factor' δ (size w) := by
      by_contra h
      have := factor_mul_factor' hδ (s := size w)
      nlinarith [factor_pos hδ h2 (factor' δ (size w) * size w)]
    dsimp only
    rw [size_smul h0, smul_smul, factor_mul_factor' hδ, one_smul]
  continuous_toFun := by
    refine (continuous_const.add (continuous_const.div (continuous_size.max continuous_const)
      fun z => ?_)).smul continuous_id
    exact (lt_max_of_lt_right (by norm_num)).ne'
  continuous_invFun := by
    refine (continuous_const.add (continuous_const.div (continuous_size.max continuous_const)
      fun z => ?_)).smul continuous_id
    exact (lt_max_of_lt_right one_pos).ne'

/-- Away from the square of the smoothing the cross is not changed. -/
theorem mem_smoothing_iff_of_lt {ε : ℝ} {z : ℂ} (h : 1 < size z) : z ∈ smoothing ε ↔ z ∈ cross :=
  ⟨fun h' => h'.elim And.right fun h' => absurd h'.1 h.ne', fun h' => .inl ⟨h.le, h'⟩⟩

/-- A stretching along the rays keeps the cross. -/
theorem smul_mem_cross_iff {c : ℝ} (hc : 0 < c) {z : ℂ} : c • z ∈ cross ↔ z ∈ cross := by
  simp [cross, hc.ne']

/-- The smoothings are kept by a stretching along the rays that keeps the numbers of size `1`. -/
theorem smul_mem_smoothing_iff {ε c d : ℝ} (hc : 0 < c) (hd : 0 < d) {z : ℂ}
    (h : 1 ≤ c * size z ↔ 1 ≤ d * size z) (h' : c * size z = 1 ↔ d * size z = 1) :
    c • z ∈ smoothing ε ↔ d • z ∈ smoothing ε := by
  have key : ∀ {c : ℝ}, 0 < c → (c • z ∈ smoothing ε ↔
      (1 ≤ c * size z ∧ z ∈ cross) ∨ (c * size z = 1 ∧ 0 ≤ ε * (z.re * z.im))) := by
    intro c hc
    rw [← size_smul hc.le, ← smul_mem_cross_iff hc]
    refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
    have e : ε * ((c • z).re * (c • z).im) = c ^ 2 * (ε * (z.re * z.im)) := by
      simp
      ring
    rw [e, mul_nonneg_iff_of_pos_left (by positivity)]
  rw [key hc, key hd, h, h']

/-- An open set that contains the numbers of size at most `1` contains slightly larger ones. -/
theorem exists_size_lt_subset {V : Set ℂ} (hV : IsOpen V) (h : ∀ z, size z ≤ 1 → z ∈ V) :
    ∃ ε > 0, ∀ z, size z < 1 + ε → z ∈ V := by
  have hc : IsCompact {z | size z ≤ 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_size continuous_const)
      ((Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun z hz => ?_)
    exact mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans hz)
  obtain ⟨ε, hε, hεV⟩ := hc.exists_thickening_subset_open hV h
  refine ⟨ε, hε, fun z hz => ?_⟩
  rcases le_or_gt (size z) 1 with h1 | h1
  · exact h z h1
  have h0 : 0 < size z := by linarith
  refine hεV (Metric.mem_thickening_iff.2 ⟨(size z)⁻¹ • z, ?_, ?_⟩)
  · exact ((size_smul (inv_nonneg.2 h0.le) z).trans (inv_mul_cancel₀ h0.ne')).le
  · have e : z - (size z)⁻¹ • z = (1 - (size z)⁻¹) • z := by rw [sub_smul, one_smul]
    have h2 : 0 ≤ 1 - (size z)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ h1.le)
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg h2]
    calc (1 - (size z)⁻¹) * ‖z‖ ≤ (1 - (size z)⁻¹) * size z :=
          mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im z) h2
      _ = size z - 1 := by rw [sub_mul, one_mul, inv_mul_cancel₀ h0.ne']
      _ < ε := by linarith

end Published2.CrossSquare
