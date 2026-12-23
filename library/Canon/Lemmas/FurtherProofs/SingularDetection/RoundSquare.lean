/-
A smooth radial map of the disc onto the rounded square.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.TorusPiece
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# From the disc to the square along the rays

The map which takes the point `√σ q`, `‖q‖ = 1`, to the point `squarePoint σ q` of level `σ` of the
square on the same ray is not smooth at the centre.  Here it is changed inside the disc of radius
`1 / 2`: the new map `z ↦ squareFactor z • z` is smooth with positive Jacobian on the open unit disc
and injective, and carries the closed disc of radius `1 / 2` onto the core of the square.

## Main definitions and results

* `FurtherProofs.SingularDetection.squareFactor`: the factor.
* `FurtherProofs.SingularDetection.squareFactor_smul_eq`: the old map outside the small disc.
* `FurtherProofs.SingularDetection.image_squareFactor_closedBall`: the image of the small disc.
-/

open Set Function Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SingularDetection

open GaugeAnalysis.KnotClosure

/-- A radial map of the plane whose factor grows along the rays has positive Jacobian. -/
theorem det_fderiv_smul_self_pos {φ : ℂ → ℝ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z) (h0 : 0 < φ z)
    (hmono : MonotoneOn (fun t : ℝ => φ (t • z)) (Ici 0)) :
    0 < (fderiv ℝ (fun w => φ w • w) z).det := by
  have hd : HasFDerivAt (fun w => φ w • w)
      (φ z • ContinuousLinearMap.id ℝ ℂ + (fderiv ℝ φ z).smulRight z) z :=
    hφ.hasFDerivAt.smul (hasFDerivAt_id z)
  have hray : HasDerivAt (fun t : ℝ => φ (t • z)) (fderiv ℝ φ z z) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => t • z) z 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
    exact hφ.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) h1 (one_smul ℝ z).symm
  have hnn : 0 ≤ fderiv ℝ φ z z := by
    rw [← hray.deriv, ← derivWithin_of_mem_nhds (Ici_mem_nhds zero_lt_one)]
    exact hmono.derivWithin_nonneg
  have hz : fderiv ℝ φ z z = z.re * fderiv ℝ φ z 1 + z.im * fderiv ℝ φ z Complex.I := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp
  rw [hz] at hnn
  rw [hd.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  simp
  nlinarith [mul_nonneg h0.le hnn, mul_pos h0 h0]

/-- A radial map of the plane whose factor is positive and grows along the rays is injective. -/
theorem injective_smul_self {φ : ℂ → ℝ} (h0 : ∀ z, 0 < φ z)
    (hmono : ∀ z, MonotoneOn (fun t : ℝ => φ (t • z)) (Ici 0)) :
    Injective fun z => φ z • z := by
  have key : ∀ {z w : ℂ}, φ z • z = φ w • w → φ w ≤ φ z → z = w := by
    intro z w h hle
    rcases eq_or_ne z 0 with rfl | hz
    · rw [smul_zero, eq_comm, smul_eq_zero] at h
      exact (h.resolve_left (h0 w).ne').symm
    · have hw : w = (φ z / φ w) • z := by
        rw [div_eq_inv_mul, mul_smul, h, inv_smul_smul₀ (h0 w).ne']
      have h1 : 1 ≤ φ z / φ w := (one_le_div (h0 w)).2 hle
      have h2 := hmono z (mem_Ici.2 zero_le_one) (mem_Ici.2 (zero_le_one.trans h1)) h1
      simp only [one_smul, ← hw] at h2
      rw [hw, hle.antisymm h2, div_self (h0 z).ne', one_smul]
  intro z w h
  rcases le_total (φ w) (φ z) with hle | hle
  · exact key h hle
  · exact (key h.symm hle).symm

/-- The function `x² y² / ‖z‖²` of `z = x + i y`, made smooth by a cut-off at the centre. -/
def squareDefect (z : ℂ) : ℝ :=
  Real.smoothTransition (8 * ‖z‖ ^ 2 - 1) * (z.re ^ 2 * z.im ^ 2 / ‖z‖ ^ 2)

/-- The factor which carries the disc to the square along the rays. -/
def squareFactor (z : ℂ) : ℝ := √(2 / (1 + √(1 - 4 * squareDefect z)))

/-- The cut-off function on a ray. -/
theorem squareDefect_smul {t : ℝ} (z : ℂ) : squareDefect (t • z) =
    Real.smoothTransition (8 * (t ^ 2 * ‖z‖ ^ 2) - 1) *
      (t ^ 2 * (z.re ^ 2 * z.im ^ 2 / ‖z‖ ^ 2)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [squareDefect]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [squareDefect]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h1 : ‖t • z‖ ^ 2 = t ^ 2 * ‖z‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [squareDefect, h1, Complex.smul_re, Complex.smul_im]
  congr 1
  simp only [smul_eq_mul]
  field_simp

/-- The cut-off function grows along the rays. -/
theorem monotoneOn_squareDefect (z : ℂ) :
    MonotoneOn (fun t : ℝ => squareDefect (t • z)) (Ici 0) := by
  intro s (hs : 0 ≤ s) t (ht : 0 ≤ t) hst
  have h2 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs hst 2
  simp only [squareDefect_smul]
  exact mul_le_mul (Real.smoothTransition.monotone (by gcongr)) (by gcongr) (by positivity)
    (Real.smoothTransition.nonneg _)

/-- The factor grows along the rays. -/
theorem monotoneOn_squareFactor (z : ℂ) :
    MonotoneOn (fun t : ℝ => squareFactor (t • z)) (Ici 0) := by
  intro s hs t ht hst
  have := monotoneOn_squareDefect z hs ht hst
  simp only [squareFactor]
  gcongr

/-- The factor is positive. -/
theorem squareFactor_pos (z : ℂ) : 0 < squareFactor z := by
  unfold squareFactor
  positivity

/-- A bound for the cut-off function. -/
theorem squareDefect_le (z : ℂ) : 4 * squareDefect z ≤ ‖z‖ ^ 2 := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.sq_norm_sub_sq_re]; ring
  have h1 : squareDefect z ≤ z.re ^ 2 * z.im ^ 2 / ‖z‖ ^ 2 :=
    mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)
  have h2 : 4 * (z.re ^ 2 * z.im ^ 2 / ‖z‖ ^ 2) ≤ ‖z‖ ^ 2 := by
    rw [← mul_div_assoc]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    rw [hsq]
    nlinarith [sq_nonneg (z.re ^ 2 - z.im ^ 2)]
  linarith

/-- The cut-off function is smooth. -/
theorem contDiff_squareDefect : ContDiff ℝ ∞ squareDefect := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 3 by norm_num)] with z hz
    rw [mem_ball_zero_iff] at hz
    rw [squareDefect, Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg z]), zero_mul]
  · have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
    exact (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)).contDiffAt.mul
      (((hre.pow 2).mul (him.pow 2)).contDiffAt.div (contDiff_norm_sq ℝ).contDiffAt
        (pow_ne_zero 2 (norm_ne_zero_iff.2 hz)))

/-- The factor is smooth on the open unit disc. -/
theorem contDiffAt_squareFactor {z : ℂ} (hz : ‖z‖ < 1) : ContDiffAt ℝ ∞ squareFactor z := by
  have h1 : 0 < 1 - 4 * squareDefect z := by
    nlinarith [squareDefect_le z, norm_nonneg z]
  have h2 : 0 < 1 + √(1 - 4 * squareDefect z) := by positivity
  exact (contDiffAt_const.div (contDiffAt_const.add ((contDiffAt_const.sub
    (contDiffAt_const.mul contDiff_squareDefect.contDiffAt)).sqrt h1.ne')) h2.ne').sqrt
      (div_pos two_pos h2).ne'

/-- From radius `1 / 2` on, the map takes a point to the point of the square on the same ray whose
level is the square of the radius. -/
theorem squareFactor_smul_eq {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) :
    squareFactor z • z = squarePoint (‖z‖ ^ 2) (z / (‖z‖ : ℂ)) := by
  have hn : 0 < ‖z‖ := by linarith
  have hd : squareDefect z = ‖z‖ ^ 2 *
      ((z / (‖z‖ : ℂ)).re ^ 2 * (z / (‖z‖ : ℂ)).im ^ 2) := by
    rw [squareDefect, Real.smoothTransition.one_of_one_le (by nlinarith), one_mul,
      Complex.div_ofReal_re, Complex.div_ofReal_im]
    field_simp
  have hr : squareRadius (‖z‖ ^ 2) (z / (‖z‖ : ℂ)) = squareFactor z * ‖z‖ := by
    rw [squareRadius, squareFactor, hd, ← Real.sqrt_sq hn.le, ← Real.sqrt_mul' _ (sq_nonneg _),
      Real.sqrt_sq hn.le]
    congr 1
    ring_nf
  rw [squarePoint, hr, Complex.real_smul, Complex.ofReal_mul, mul_assoc,
    mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]

/-- The image of the disc of radius `3 / 4` lies in the disc of radius `9 / 10`. -/
theorem norm_squareFactor_smul_lt {z : ℂ} (hz : ‖z‖ < 3 / 4) : ‖squareFactor z • z‖ < 9 / 10 := by
  have hn := norm_nonneg z
  have hs : ‖z‖ ^ 2 < 9 / 16 := by nlinarith
  have h1 : 1 - ‖z‖ ^ 2 ≤ √(1 - 4 * squareDefect z) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [squareDefect_le z, sq_nonneg ‖z‖]
  have h2 : squareFactor z ^ 2 * ‖z‖ ^ 2 < (9 / 10) ^ 2 := by
    rw [squareFactor, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [norm_smul, Real.norm_of_nonneg (squareFactor_pos z).le]
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rwa [mul_pow])

/-- The core of the square is star-shaped. -/
theorem smul_mem_core {p : ℂ} (hp : p ∈ core) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    c • p ∈ core := by
  obtain ⟨hu, hv, hL⟩ := hp
  have hc : c ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.smul_re, smul_eq_mul, mul_pow]
    exact mul_le_one₀ hc (sq_nonneg _) hu
  · simp only [Complex.smul_im, smul_eq_mul, mul_pow]
    exact mul_le_one₀ hc (sq_nonneg _) hv
  · refine le_trans ?_ hL
    simp only [squareLevel, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_pow]
    have h2 : p.re ^ 2 * p.im ^ 2 * (1 + c ^ 2) ≤ p.re ^ 2 + p.im ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg p.re) (sub_nonneg.2 hv),
        mul_nonneg (sq_nonneg p.im) (sub_nonneg.2 hu),
        mul_nonneg (mul_nonneg (sq_nonneg p.re) (sq_nonneg p.im)) (sub_nonneg.2 hc)]
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 h2)]

/-- The closed disc of radius `1 / 2` is carried onto the core of the square. -/
theorem image_squareFactor_closedBall :
    (fun z => squareFactor z • z) '' closedBall (0 : ℂ) (1 / 2) = core := by
  have hunit : ∀ {p : ℂ}, p ≠ 0 → ‖(2 * ‖p‖)⁻¹ • p‖ = 1 / 2 ∧
      (2 * ‖p‖) • (2 * ‖p‖)⁻¹ • p = p := fun {p} hp => by
    have hn : 0 < ‖p‖ := norm_pos_iff.2 hp
    refine ⟨?_, smul_inv_smul₀ (by positivity) p⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hq1 : ∀ {p : ℂ}, p ≠ 0 → ‖p / (‖p‖ : ℂ)‖ = 1 := fun {p} hp => by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hp)]
  refine subset_antisymm ?_ fun p hp => ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    rcases eq_or_ne z 0 with rfl | h0
    · simp [core, squareLevel]
    obtain ⟨hwn, hz2⟩ := hunit h0
    set w : ℂ := (2 * ‖z‖)⁻¹ • z
    have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
    have hle : squareFactor z ≤ squareFactor w := by
      have := monotoneOn_squareFactor w (mem_Ici.2 (by positivity : 0 ≤ 2 * ‖z‖))
        (mem_Ici.2 zero_le_one) (by linarith)
      simpa only [hz2, one_smul] using this
    have hcore : squareFactor w • w ∈ core := by
      have hq : (w / (‖w‖ : ℂ)).re ^ 2 + (w / (‖w‖ : ℂ)).im ^ 2 = 1 := by
        have h := hq1 (p := w) (norm_ne_zero_iff.1 (by rw [hwn]; norm_num))
        rw [← Complex.sq_norm_sub_sq_re, h]
        ring
      rw [squareFactor_smul_eq hwn.ge]
      obtain ⟨h1, h2, -⟩ := squarePoint_mem (σ := ‖w‖ ^ 2) (by rw [hwn]; norm_num)
        (by rw [hwn]; norm_num) hq
      refine ⟨h1, h2, ?_⟩
      rw [squareLevel_squarePoint (by rw [hwn]; norm_num) (by rw [hwn]; norm_num) hq, hwn]
      norm_num
    have := smul_mem_core hcore (c := squareFactor z * (2 * ‖z‖) / squareFactor w)
      (by have := squareFactor_pos z; have := squareFactor_pos w; positivity)
      (by rw [div_le_one (squareFactor_pos w)]
          exact (mul_le_of_le_one_right (squareFactor_pos z).le (by linarith)).trans hle)
    rwa [smul_smul, div_mul_cancel₀ _ (squareFactor_pos w).ne', mul_smul, hz2] at this
  · rcases eq_or_ne p 0 with rfl | h0
    · exact ⟨0, by simp, by simp⟩
    obtain ⟨hwn, hp2⟩ := hunit h0
    set w : ℂ := (2 * ‖p‖)⁻¹ • p with hw
    have hn : 0 < ‖p‖ := norm_pos_iff.2 h0
    have hwq : w / (‖w‖ : ℂ) = p / (‖p‖ : ℂ) := by
      have : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [hwn, hw, Complex.real_smul]
      push_cast
      field_simp
    have hnr : ∀ σ, ‖squarePoint σ (p / (‖p‖ : ℂ))‖ = squareRadius σ (p / (‖p‖ : ℂ)) := fun σ => by
      rw [squarePoint, norm_mul, hq1 h0, mul_one, Complex.norm_real]
      exact Real.norm_of_nonneg (Real.sqrt_nonneg _)
    have e1 : squareRadius (squareLevel p) (p / (‖p‖ : ℂ)) = ‖p‖ := by
      rw [← hnr, squarePoint_squareLevel h0 hp.1 hp.2.1]
    have e2 : squareFactor w / 2 = squareRadius (1 / 4) (p / (‖p‖ : ℂ)) := by
      have h := congrArg norm (squareFactor_smul_eq hwn.ge)
      rw [hwq, hnr, norm_smul, Real.norm_of_nonneg (squareFactor_pos w).le, hwn] at h
      rw [← mul_one_div, h]
      norm_num
    have h3 : ‖p‖ ≤ squareFactor w / 2 := by
      rw [← e1, e2, squareRadius, squareRadius]
      have := hp.2.2
      gcongr
    have hc : ContinuousOn (fun t : ℝ => squareFactor (t • w) * t) (Icc 0 1) := by
      intro t ht
      refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ continuousAt_id)
      refine ContinuousAt.comp (f := fun t : ℝ => t • w) (contDiffAt_squareFactor ?_).continuousAt
        (continuous_id.smul continuous_const).continuousAt
      rw [norm_smul, Real.norm_of_nonneg ht.1, hwn]
      linarith [ht.2]
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc zero_le_one hc
      (show 2 * ‖p‖ ∈ _ from ⟨by simp, by simp only [one_smul, mul_one]; linarith⟩)
    refine ⟨t • w, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1, hwn]
      linarith [ht.2]
    · simp only [smul_smul] at hte ⊢
      rw [hte, hp2]

end FurtherProofs.SingularDetection

end
