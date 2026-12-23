/-
The meridian of a circle that crosses a sphere once.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SphereShell

/-!
# The rest of the sphere

A circle crosses a sphere once.  Its meridian bounds a disc off the circle: one goes along the tube
to the sphere and then over the sphere.

## Main results

* `InstantonKnot.IsDualTube.exists_meridianDisc`
-/

open scoped Manifold ContDiff
open Set Knot

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The points of the sphere without the pole, with the ray to the meridian of the tube: the
direction of the disc. -/
def capVector (ρ : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ρ * (z / (max ‖z‖ (1 / 2) : ℝ)).re, ρ * (z / (max ‖z‖ (1 / 2) : ℝ)).im, min 1 (4 * ‖z‖ - 1)]

/-- The distance from the origin, in units of the length of the direction. -/
def capScale (ρ : ℝ) (z : ℂ) : ℝ :=
  (1 - max 0 (2 * ‖z‖ - 1)) / ‖capVector ρ z‖ + max 0 (2 * ‖z‖ - 1)

/-- The directions depend continuously on the point. -/
theorem continuous_capVector (ρ : ℝ) : Continuous (capVector ρ) := by
  have h : Continuous fun z : ℂ => z / (max ‖z‖ (1 / 2) : ℝ) :=
    continuous_id.div (Complex.continuous_ofReal.comp (continuous_norm.max continuous_const))
      fun z => Complex.ofReal_ne_zero.2 (lt_max_of_lt_right (by norm_num)).ne'
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const.mul (Complex.continuous_re.comp h)
  · exact continuous_const.mul (Complex.continuous_im.comp h)
  · exact continuous_const.min ((continuous_const.mul continuous_norm).sub continuous_const)

/-- The length of the directions. -/
theorem norm_sq_capVector (ρ : ℝ) (z : ℂ) :
    ‖capVector ρ z‖ ^ 2 = ρ ^ 2 * (‖z‖ / max ‖z‖ (1 / 2)) ^ 2 + min 1 (4 * ‖z‖ - 1) ^ 2 := by
  have h : (‖z‖ / max ‖z‖ (1 / 2)) ^ 2 = (z / (max ‖z‖ (1 / 2) : ℝ)).re ^ 2 +
      (z / (max ‖z‖ (1 / 2) : ℝ)).im ^ 2 := by
    have h1 : ‖z‖ / max ‖z‖ (1 / 2) = ‖z / (max ‖z‖ (1 / 2) : ℝ)‖ := by
      rw [norm_div, Complex.norm_of_nonneg (le_max_of_le_left (norm_nonneg z))]
    rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h]
  simp only [capVector, Real.norm_eq_abs, sq_abs]
  show (ρ * _) ^ 2 + (ρ * _) ^ 2 + min 1 (4 * ‖z‖ - 1) ^ 2 = _
  ring

/-- The directions are not zero. -/
theorem capVector_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) : capVector ρ z ≠ 0 := by
  intro h
  have h1 := norm_sq_capVector ρ z
  rw [h, norm_zero] at h1
  rcases eq_or_ne z 0 with rfl | hz
  · norm_num at h1
  · have h2 : 0 < ‖z‖ / max ‖z‖ (1 / 2) :=
      div_pos (norm_pos_iff.2 hz) (lt_max_of_lt_right (by norm_num))
    have h3 : 0 < ρ ^ 2 * (‖z‖ / max ‖z‖ (1 / 2)) ^ 2 := by positivity
    linarith [sq_nonneg (min 1 (4 * ‖z‖ - 1))]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {β : EuclideanSpace ℝ (Fin 3) → Y}
  {δ ε ρ : ℝ}

/-- **The meridian bounds the rest of the sphere.** -/
theorem IsDualTube.exists_meridianDisc {K : Link (𝓡 3) Y 1} {T : Tube K}
    (hT : IsDualTube β T δ ε ρ) (hβ : IsSphereShell o β δ) :
    ∃ D : ℂ → Y, ContinuousOn D (Metric.closedBall 0 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, D z ∉ range (K 0)) ∧
      ∀ z, ‖z‖ = 1 → D z = T 0 (0, z) := by
  have h0 := hT.pos
  have h1 := hT.lt
  have h2 := hT.le
  have h3 := hβ.lt_one
  have hc : Continuous (capScale ρ) := by
    have h : Continuous fun z : ℂ => max 0 (2 * ‖z‖ - 1) := by fun_prop
    exact ((continuous_const.sub h).div (continuous_capVector ρ).norm
      fun z => norm_ne_zero_iff.2 (capVector_ne_zero h0 z)).add h
  -- near the centre: points of the sphere
  have hA (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) : ‖capScale ρ z • capVector ρ z‖ = 1 := by
    have h4 := norm_pos_iff.2 (capVector_ne_zero h0 z)
    rw [capScale, max_eq_left (by linarith), norm_smul, sub_zero, add_zero, Real.norm_of_nonneg
      (by positivity), one_div_mul_cancel h4.ne']
  -- near the edge: points of the tube
  have hB (z : ℂ) (hz : 1 / 2 ≤ ‖z‖) (hz' : ‖z‖ ≤ 1) : 1 - ρ ≤ capScale ρ z ∧ capScale ρ z ≤ 1 ∧
      capScale ρ z • capVector ρ z = !₂[ρ * (capScale ρ z * (z / ‖z‖)).re,
        ρ * (capScale ρ z * (z / ‖z‖)).im, 1 + (capScale ρ z - 1)] ∧
      |‖capScale ρ z • capVector ρ z‖ - 1| < δ := by
    have h4 : max ‖z‖ (1 / 2) = ‖z‖ := max_eq_left hz
    have h5 : min 1 (4 * ‖z‖ - 1) = 1 := min_eq_left (by linarith)
    have h6 : ‖capVector ρ z‖ ^ 2 = ρ ^ 2 + 1 := by
      rw [norm_sq_capVector, h4, h5, div_self (by linarith)]
      ring
    have h7 := norm_nonneg (capVector ρ z)
    have h8 : 1 ≤ ‖capVector ρ z‖ := by nlinarith
    have h9 : ‖capVector ρ z‖ ≤ 1 + ρ := by nlinarith
    have h10 : 1 - ρ ≤ 1 / ‖capVector ρ z‖ := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h11 : 1 / ‖capVector ρ z‖ ≤ 1 := (div_le_one (by linarith)).2 h8
    have h12 : capScale ρ z = (1 - (2 * ‖z‖ - 1)) * (1 / ‖capVector ρ z‖) + (2 * ‖z‖ - 1) := by
      rw [capScale, max_eq_right (by linarith)]
      ring
    have h13 : capScale ρ z * ‖capVector ρ z‖ =
        (1 - (2 * ‖z‖ - 1)) + (2 * ‖z‖ - 1) * ‖capVector ρ z‖ := by
      rw [h12]
      field_simp
    have h14 : 1 - ρ ≤ capScale ρ z := by
      rw [h12]
      nlinarith
    refine ⟨h14, by rw [h12]; nlinarith, ?_, ?_⟩
    · ext i
      fin_cases i
      · show capScale ρ z * (ρ * (z / (max ‖z‖ (1 / 2) : ℝ)).re) = ρ * ((capScale ρ z : ℂ) * _).re
        rw [h4, Complex.re_ofReal_mul, mul_left_comm]
      · show capScale ρ z * (ρ * (z / (max ‖z‖ (1 / 2) : ℝ)).im) = ρ * ((capScale ρ z : ℂ) * _).im
        rw [h4, Complex.im_ofReal_mul, mul_left_comm]
      · show capScale ρ z * min 1 (4 * ‖z‖ - 1) = 1 + (capScale ρ z - 1)
        rw [h5]
        ring
    · rw [norm_smul, Real.norm_of_nonneg (by linarith), h13, abs_lt]
      constructor <;> nlinarith
  refine ⟨fun z => β (capScale ρ z • capVector ρ z), fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hz' := mem_closedBall_zero_iff.1 hz
    have h4 : |‖capScale ρ z • capVector ρ z‖ - 1| < δ := by
      rcases le_total ‖z‖ (1 / 2) with h | h
      · rw [hA z h, sub_self, abs_zero]
        exact hβ.pos
      · exact (hB z h hz').2.2.2
    exact (ContinuousAt.comp (f := fun z => capScale ρ z • capVector ρ z)
      (hβ.isLocalDiffeomorphAt _ h4).contMDiffAt.continuousAt
      (hc.smul (continuous_capVector ρ)).continuousAt).continuousWithinAt
  · rintro ⟨t, ht⟩
    have hz' := mem_closedBall_zero_iff.1 hz
    rcases le_total (1 / 2) ‖z‖ with h | h
    · obtain ⟨h4, h5, h6, -⟩ := hB z h hz'
      have h7 : ‖(capScale ρ z : ℂ) * (z / ‖z‖)‖ = capScale ρ z := by
        rw [norm_mul, norm_div, Complex.norm_of_nonneg (norm_nonneg z), div_self (by linarith),
          mul_one, Complex.norm_of_nonneg (by linarith)]
      simp only [h6] at ht
      rw [← hT.apply_eq _ _ (abs_le.2 ⟨by linarith, by linarith⟩) (by rw [h7]; linarith),
        ← T.core] at ht
      have h8 := T.disc_eq_of_apply_eq ht
      rw [← h8, norm_zero] at h7
      linarith
    · have hpi := Real.pi_pos
      obtain ⟨t', ht', h4⟩ : ∃ t', |t'| ≤ Real.pi ∧ K 0 t' = K 0 t := by
        refine ⟨t - round (t / (2 * Real.pi)) • (2 * Real.pi), ?_, (K.periodic 0).sub_zsmul_eq _⟩
        have h5 := abs_sub_round (t / (2 * Real.pi))
        have h6 : t - round (t / (2 * Real.pi)) • (2 * Real.pi) =
            (t / (2 * Real.pi) - round (t / (2 * Real.pi))) * (2 * Real.pi) := by
          rw [zsmul_eq_mul, sub_mul, div_mul_cancel₀ _ (by positivity)]
        rw [h6, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        nlinarith
      rw [← h4, ← T.core] at ht
      rcases le_total ε |t'| with h5 | h5
      · exact hT.notMem t' 0 h5 ht' (by simp) (ht ▸ mem_image_of_mem β (by simpa using hA z h))
      · rw [hT.apply_eq t' 0 h5 (by simp)] at ht
        have h6 : ‖!₂[ρ * (0 : ℂ).re, ρ * (0 : ℂ).im, 1 + t']‖ = 1 + t' := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
          simp [Real.sqrt_sq (by linarith [(abs_le.1 h5).1] : 0 ≤ 1 + t')]
        have h7 := hβ.injOn (by
          rw [mem_ofPred_eq, h6, add_sub_cancel_left]
          linarith) (by
          rw [mem_ofPred_eq, hA z h, sub_self, abs_zero]
          exact hβ.pos) ht
        have h8 : 0 < capScale ρ z := by
          rw [capScale, max_eq_left (by linarith), sub_zero, add_zero]
          exact one_div_pos.2 (norm_pos_iff.2 (capVector_ne_zero h0 z))
        have h9 (i : Fin 3) := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h7
        have h10 : ρ * 0 = capScale ρ z * (ρ * (z / (max ‖z‖ (1 / 2) : ℝ)).re) := h9 0
        have h11 : ρ * 0 = capScale ρ z * (ρ * (z / (max ‖z‖ (1 / 2) : ℝ)).im) := h9 1
        have h12 : 1 + t' = capScale ρ z * min 1 (4 * ‖z‖ - 1) := h9 2
        have h13 : z / (max ‖z‖ (1 / 2) : ℝ) = 0 := Complex.ext
          (by simpa [h0.ne', h8.ne'] using h10.symm) (by simpa [h0.ne', h8.ne'] using h11.symm)
        rw [max_eq_right h, div_eq_zero_iff, or_iff_left (by norm_num)] at h13
        subst h13
        rw [norm_zero, min_eq_right (by norm_num)] at h12
        linarith [(abs_le.1 h5).1]
  · obtain ⟨-, -, h6, -⟩ := hB z (by linarith) hz.le
    have h7 : capScale ρ z = 1 := by
      rw [capScale, hz]
      norm_num
    show β (capScale ρ z • capVector ρ z) = _
    rw [h6, hT.apply_eq 0 z (by simp; linarith) (by linarith), h7, hz]
    simp

end FurtherProofs.InstantonKnot

end
