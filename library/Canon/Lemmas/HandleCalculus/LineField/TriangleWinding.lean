/-
Changes of logarithms along the sides of a triangle.
-/
import Canon.Lemmas.Topology.LogChange
import Mathlib.Analysis.Convex.Segment

/-!
# The turning of a triangle about a point

Along the three sides of a triangle the logarithm changes by `2 π i` in all when the triangle is
positively oriented and has the origin inside.

## Main statements

* `Complex.logChange_segment`: the change along a segment that misses the origin.
* `Complex.sum_logChange_segment_eq_two_pi_I`: round the origin it changes by `2 π i`.
-/

open Set
open scoped Real ComplexConjugate

namespace Complex

/-- The segment from `u` to `v` as a curve. -/
def segmentCurve (u v : ℂ) (s : unitInterval) : ℂ :=
  ((1 - (s : ℝ) : ℝ) : ℂ) * u + ((s : ℝ) : ℂ) * v

/-- The curve of a segment is continuous. -/
theorem continuous_segmentCurve (u v : ℂ) : Continuous (segmentCurve u v) := by
  unfold segmentCurve; fun_prop

/-- The curve of a segment runs in the segment. -/
theorem segmentCurve_mem (u v : ℂ) (s : unitInterval) : segmentCurve u v s ∈ segment ℝ u v :=
  ⟨1 - (s : ℝ), s, sub_nonneg.2 s.2.2, s.2.1, by ring, by simp [segmentCurve, real_smul]⟩

/-- Along a segment that misses the origin the logarithm changes by the principal logarithm of
the ratio of the ends. -/
theorem logChange_segment {u v : ℂ} (h : (0 : ℂ) ∉ segment ℝ u v) :
    logChange (segmentCurve u v) = log (v / u) := by
  have hu : u ≠ 0 := fun e => h (e ▸ left_mem_segment ℝ u v)
  have hne : ∀ s, segmentCurve u v s ≠ 0 := fun s e => h (e ▸ segmentCurve_mem u v s)
  have hslit : ∀ s, u⁻¹ * segmentCurve u v s ∈ slitPlane := by
    intro s
    rw [mem_slitPlane_iff_not_le_zero]
    intro hle
    have e : u⁻¹ * segmentCurve u v s =
        ((1 - (s : ℝ) : ℝ) : ℂ) + ((s : ℝ) : ℂ) * (u⁻¹ * v) := by
      simp only [segmentCurve]; field_simp
    rw [e] at hle
    obtain ⟨z, hz⟩ : ∃ z, u⁻¹ * v = z := ⟨_, rfl⟩
    rw [hz] at hle
    obtain ⟨hre, him⟩ := Complex.le_def.1 hle
    simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, add_im, mul_im,
      zero_add, add_zero, zero_re, zero_im] at hre him
    rcases eq_or_ne (s : ℝ) 0 with hs | hs
    · rw [hs] at hre; norm_num at hre
    · have hwi : z.im = 0 := (mul_eq_zero.1 him).resolve_left hs
      have hw : z.re ≤ 0 := by
        nlinarith [lt_of_le_of_ne s.2.1 (Ne.symm hs), s.2.2]
      have h1 : 1 - z.re ≠ 0 := by linarith
      let t : unitInterval := ⟨1 / (1 - z.re), by
        constructor
        · exact div_nonneg zero_le_one (by linarith)
        · rw [div_le_one (by linarith)]; linarith⟩
      refine hne t ?_
      have hv : v = (z.re : ℂ) * u := by
        rw [show (z.re : ℂ) = z from Complex.ext (by simp) (by simp [hwi]), ← hz,
          mul_comm, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
      rw [segmentCurve, hv, ← mul_assoc, ← add_mul, ← ofReal_mul, ← ofReal_add]
      simp only [mul_eq_zero, ofReal_eq_zero, t]
      left
      field_simp
      ring
  rw [← logChange_const_mul (inv_ne_zero hu) (continuous_segmentCurve u v) hne]
  refine (logChange_of_mem_slitPlane (γ := fun s => u⁻¹ * segmentCurve u v s)
    (continuous_const.mul (continuous_segmentCurve u v)) hslit).trans ?_
  simp [segmentCurve, hu, div_eq_inv_mul]

/-- Along the sides of a positively oriented triangle round the origin the logarithm changes by
`2 π i`. -/
theorem sum_logChange_segment_eq_two_pi_I {u v w : ℂ} (huv : 0 < (conj u * v).im)
    (hvw : 0 < (conj v * w).im) (hwu : 0 < (conj w * u).im) :
    logChange (segmentCurve u v) + logChange (segmentCurve v w) + logChange (segmentCurve w u) =
      2 * π * I := by
  have key : ∀ {a b : ℂ}, 0 < (conj a * b).im → a ≠ 0 ∧ b ≠ 0 ∧ 0 < arg (b / a) ∧
      arg (b / a) < π ∧ (0 : ℂ) ∉ segment ℝ a b := by
    intro a b h
    have ha : a ≠ 0 := by rintro rfl; simp at h
    have hb : b ≠ 0 := by rintro rfl; simp at h
    have him : 0 < (b / a).im := by
      rw [div_eq_mul_inv, inv_def, ← mul_assoc, mul_comm b, im_mul_ofReal]
      exact mul_pos h (inv_pos.2 (normSq_pos.2 ha))
    refine ⟨ha, hb, ?_, ?_, ?_⟩
    · refine lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun e => ?_
      exact him.ne' (arg_eq_zero_iff.1 e.symm).2
    · refine lt_of_le_of_ne (arg_le_pi _) fun e => him.ne' (arg_eq_pi_iff.1 e).2
    · rintro ⟨p, q, hp, hq, hpq, e⟩
      have e' := congrArg (fun z => (conj a * z).im) e
      simp only [real_smul, mul_add, mul_left_comm (conj a), add_im, im_ofReal_mul, mul_zero,
        zero_im, ← normSq_eq_conj_mul_self, ofReal_im, mul_zero, zero_add] at e'
      rcases (mul_eq_zero.1 e') with e'' | e''
      · rw [e''] at hpq e; simp [show p = 1 by linarith, ha] at e
      · exact h.ne' e''
  obtain ⟨hu, hv, a1, a1', s1⟩ := key huv
  obtain ⟨-, hw, a2, a2', s2⟩ := key hvw
  obtain ⟨-, -, a3, a3', s3⟩ := key hwu
  rw [logChange_segment s1, logChange_segment s2, logChange_segment s3]
  have hexp : exp (log (v / u) + log (w / v) + log (u / w)) = 1 := by
    rw [exp_add, exp_add, exp_log (div_ne_zero hv hu), exp_log (div_ne_zero hw hv),
      exp_log (div_ne_zero hu hw)]
    field_simp
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 hexp
  have him := congrArg Complex.im hn
  simp only [add_im, log_im] at him
  have him' : arg (v / u) + arg (w / v) + arg (u / w) = n * (2 * π) := by simpa using him
  have hn1 : n = 1 := by
    have hπ := Real.pi_pos
    have h0 : (0 : ℝ) < n := by nlinarith
    have h2 : (n : ℝ) < 2 := by nlinarith
    have : 0 < n := by exact_mod_cast h0
    have : n < 2 := by exact_mod_cast h2
    omega
  rw [hn, hn1]; simp

end Complex
