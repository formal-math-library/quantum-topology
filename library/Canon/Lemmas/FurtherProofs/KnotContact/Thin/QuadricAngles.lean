/-
The covectors of a thin knot in the quadric.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Coordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Chords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Covectors
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Tame
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Covectors of a thin knot in the quadric

The third coordinate of a covector in the quadric is the sine of its angle, up to an imaginary part
that says on which strand it lies.  The quotient of the two others turns with the angle round the
axis, exactly so where the strands are parallel to the circle.

## Main result

* `KnotContact.Thin.IsSteep.exists_quadric_angles`: the angles and their bounds.
-/

open Filter Complex
open Braid.ClosedBraid (cyl)
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

/-- The slope of a covector along the circle. -/
private def tilt (R a b φ : ℝ) : ℝ :=
  -(a * Real.cos φ + b * Real.sin φ) / R

variable {θ φ R Z a b : ℝ} {p : Space}

/-- The direction of a covector across the curve. -/
private theorem direction_eq (hR : R ≠ 0) (hp : HasAngle θ φ p)
    (h0 : ⟪(!₂[a * Real.cos θ - R * Real.sin θ, a * Real.sin θ + R * Real.cos θ, b] : Space),
      p⟫ = 0) (q : Space) :
    direction (q, p) = (√(1 + tilt R a b φ ^ 2))⁻¹ •
      !₂[Real.cos φ * Real.cos θ - tilt R a b φ * Real.sin θ,
        Real.cos φ * Real.sin θ + tilt R a b φ * Real.cos θ, Real.sin φ] := by
  obtain ⟨s, hs, h1, h2⟩ := hp
  have h3 : p = s • !₂[Real.cos φ * Real.cos θ - tilt R a b φ * Real.sin θ,
      Real.cos φ * Real.sin θ + tilt R a b φ * Real.cos θ, Real.sin φ] := by
    have h4 : p = !₂[p 0, p 1, p 2] := by
      ext i
      fin_cases i <;> rfl
    rw [h4, cyl, inner_vec] at h1
    rw [h4, inner_vec, h2] at h0
    have h5 : R * tilt R a b φ = -(a * Real.cos φ + b * Real.sin φ) := mul_div_cancel₀ _ hR
    have h6 : -Real.sin θ * p 0 + Real.cos θ * p 1 = s * tilt R a b φ := by
      refine mul_left_cancel₀ hR ?_
      linear_combination h0 - a * h1 - s * h5
    rw [h4]
    ext i
    fin_cases i
    · simp
      linear_combination Real.cos θ * h1 - Real.sin θ * h6 - p 0 * Real.sin_sq_add_cos_sq θ
    · simp
      linear_combination Real.sin θ * h1 + Real.cos θ * h6 - p 1 * Real.sin_sq_add_cos_sq θ
    · simpa using h2
  have h4 : ‖(!₂[Real.cos φ * Real.cos θ - tilt R a b φ * Real.sin θ,
      Real.cos φ * Real.sin θ + tilt R a b φ * Real.cos θ, Real.sin φ] : Space)‖ =
        √(1 + tilt R a b φ ^ 2) := by
    rw [norm_eq_sqrt_real_inner, inner_vec]
    congr 1
    linear_combination (Real.cos φ ^ 2 + tilt R a b φ ^ 2) * Real.sin_sq_add_cos_sq θ +
      Real.sin_sq_add_cos_sq φ
  rw [direction, h3, norm_smul, Real.norm_of_nonneg hs.le, h4, smul_smul, mul_inv,
    mul_right_comm, inv_mul_cancel₀ hs.ne', one_mul]

/-- The factor of the direction of a covector in the quadric, when it has the slope `β`. -/
private def factor (R Z β φ : ℝ) : ℂ :=
  let A := (√(1 + β ^ 2))⁻¹
  let L := A * (R * Real.cos φ + Z * Real.sin φ)
  A * (√(1 + (R ^ 2 + Z ^ 2 - L ^ 2)) - L * I)

/-- The coordinates of a covector across the curve in the quadric. -/
private theorem quadricPoint_eq (hR : R ≠ 0) (hp : HasAngle θ φ p)
    (h0 : ⟪(!₂[a * Real.cos θ - R * Real.sin θ, a * Real.sin θ + R * Real.cos θ, b] : Space),
      p⟫ = 0) {w : Fin 3 → ℂ} (hw : w = quadricPoint (cyl (R, Z) θ, p)) :
    let β := tilt R a b φ
    w 0 + w 1 * I = exp (θ * I) * (factor R Z β φ * (cos φ + β * I) + R * I) ∧
      w 0 - w 1 * I = exp (-(θ * I)) * (factor R Z β φ * (cos φ - β * I) + R * I) ∧
        w 2 = factor R Z β φ * sin φ + Z * I := by
  intro β
  have h1 := direction_eq hR hp h0 (cyl (R, Z) θ)
  have hp0 : p ≠ 0 := by
    rintro rfl
    obtain ⟨s, hs, h2, h3⟩ := hp
    simp only [inner_zero_right, PiLp.zero_apply] at h2 h3
    have := Real.sin_sq_add_cos_sq φ
    rw [(mul_eq_zero.1 h2.symm).resolve_left hs.ne', (mul_eq_zero.1 h3.symm).resolve_left hs.ne']
      at this
    norm_num at this
  set e := direction (cyl (R, Z) θ, p)
  set A := (√(1 + β ^ 2))⁻¹ with hA
  have h2 : level (cyl (R, Z) θ, p) = A * (R * Real.cos φ + Z * Real.sin φ) := by
    change ⟪cyl (R, Z) θ, e⟫ = _
    rw [h1, inner_smul_right, cyl, inner_vec]
    linear_combination A * R * Real.cos φ * Real.sin_sq_add_cos_sq θ
  set L := A * (R * Real.cos φ + Z * Real.sin φ) with hL
  have h3 : ‖foot (cyl (R, Z) θ, p)‖ ^ 2 = R ^ 2 + Z ^ 2 - L ^ 2 := by
    have h4 : ‖e‖ = 1 := norm_direction hp0
    have h5 : ‖cyl (R, Z) θ‖ ^ 2 = R ^ 2 + Z ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, cyl, inner_vec]
      linear_combination R ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [foot, norm_sub_sq_real, norm_smul, inner_smul_right, h5]
    change _ - 2 * (_ * level (cyl (R, Z) θ, p)) + (_ * ‖e‖) ^ 2 = _
    rw [h2, h4, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have h4 (i) : w i = (√(1 + (R ^ 2 + Z ^ 2 - L ^ 2)) - L * I) * e i + cyl (R, Z) θ i * I := by
    rw [hw, quadricPoint, h3, foot, h2]
    change _ + ((cyl (R, Z) θ i - L * e i : ℝ) : ℂ) * I = _
    push_cast
    ring
  have h5 : factor R Z β φ = A * (√(1 + (R ^ 2 + Z ^ 2 - L ^ 2)) - L * I) := rfl
  have h6 : exp (-(θ * I)) = cos θ - sin θ * I := by
    rw [← neg_mul, exp_mul_I, cos_neg, sin_neg, neg_mul, sub_eq_add_neg]
  have h7 : (e 0 : ℂ) = A * (cos φ * cos θ - β * sin θ) := by
    rw [h1]
    simp [A, β]
  have h8 : (e 1 : ℂ) = A * (cos φ * sin θ + β * cos θ) := by
    rw [h1]
    simp [A, β]
  have h9 : (e 2 : ℂ) = A * sin φ := by
    rw [h1]
    simp [A, β]
  simp only [h4, h5, h6, h7, h8, h9, exp_mul_I, cyl]
  set M : ℂ := √(1 + (R ^ 2 + Z ^ 2 - L ^ 2)) - L * I
  refine ⟨?_, ?_, ?_⟩
  · simp
    linear_combination (-M * A * β * sin θ) * I_sq
  · simp
    linear_combination (-M * A * β * sin θ) * I_sq
  · simp
    ring

private theorem sq_add_sq_eq (R Z φ : ℝ) : (R * Real.cos φ + Z * Real.sin φ) ^ 2 +
    (Z * Real.cos φ - R * Real.sin φ) ^ 2 = R ^ 2 + Z ^ 2 := by
  linear_combination (R ^ 2 + Z ^ 2) * Real.sin_sq_add_cos_sq φ

/-- The factor when the slope is small. -/
private theorem norm_factor_sub_le {R Z : ℝ} (h : R ^ 2 + Z ^ 2 ≤ 4) (β φ : ℝ) :
    ‖factor R Z β φ - (√(1 + (Z * Real.cos φ - R * Real.sin φ) ^ 2) -
      (R * Real.cos φ + Z * Real.sin φ : ℝ) * I)‖ ≤ 7 * β ^ 2 := by
  have h1 := sq_add_sq_eq R Z φ
  set f := R * Real.cos φ + Z * Real.sin φ with hf
  set g := Z * Real.cos φ - R * Real.sin φ
  have hf2 := sq_nonneg f
  have hg2 := sq_nonneg g
  set A := (√(1 + β ^ 2))⁻¹ with hA
  have hA0 : 0 < A := by positivity
  have hA1 : A ^ 2 * (1 + β ^ 2) = 1 := by
    rw [hA, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hA2 : A ^ 2 ≤ 1 := by linarith [mul_nonneg (sq_nonneg A) (sq_nonneg β)]
  have hA3 : 1 - A ^ 2 ≤ β ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hA2 (sq_nonneg β)]
  have hA4 : (A * f) ^ 2 ≤ f ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left hf2 hA2
  set N := √(1 + (R ^ 2 + Z ^ 2 - (A * f) ^ 2)) with hN
  set N' := √(1 + g ^ 2) with hN'
  have h3 : factor R Z β φ - (N' - f * I) = (A * N - N' : ℝ) + ((1 - A ^ 2) * f : ℝ) * I := by
    change A * (N - (A * f : ℝ) * I) - (N' - f * I) = _
    push_cast
    ring
  have h4 : (A * N - N') * (A * N + N') = (1 - A ^ 2) * ((A * f) ^ 2 - 1 - g ^ 2) := by
    have h5 : N ^ 2 = 1 + (R ^ 2 + Z ^ 2 - (A * f) ^ 2) := Real.sq_sqrt (by linarith)
    have h6 : N' ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
    linear_combination A ^ 2 * h5 - h6 - A ^ 2 * h1
  have h5 : 1 ≤ A * N + N' :=
    le_add_of_nonneg_of_le (by positivity) (Real.one_le_sqrt.2 (by linarith))
  have h6 : |A * N - N'| ≤ 5 * β ^ 2 := by
    refine (le_mul_of_one_le_right (abs_nonneg _) (h5.trans (le_abs_self _))).trans ?_
    rw [← abs_mul, h4, abs_mul, abs_of_nonneg (by linarith), mul_comm]
    refine mul_le_mul (abs_le.2 ?_) hA3 (by linarith) (by norm_num)
    constructor <;> linarith [sq_nonneg (A * f)]
  have h7 : |(1 - A ^ 2) * f| ≤ 2 * β ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith), mul_comm]
    exact mul_le_mul (abs_le_of_sq_le_sq (by linarith) (by norm_num)) hA3 (by linarith)
      (by norm_num)
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

private theorem norm_factor_le {R Z : ℝ} (h : R ^ 2 + Z ^ 2 ≤ 4) (β φ : ℝ) :
    ‖factor R Z β φ‖ ≤ 3 := by
  set f := R * Real.cos φ + Z * Real.sin φ
  set A := (√(1 + β ^ 2))⁻¹ with hA
  have hA0 : 0 < A := by positivity
  have hA1 : A ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg β]))
  have h1 : (A * f) ^ 2 ≤ R ^ 2 + Z ^ 2 := by
    rw [← sq_add_sq_eq R Z φ]
    nlinarith [sq_nonneg (Z * Real.cos φ - R * Real.sin φ), sq_nonneg f, mul_le_mul hA1 hA1 hA0.le
      zero_le_one, mul_le_mul_of_nonneg_right (mul_le_mul hA1 hA1 hA0.le zero_le_one) (sq_nonneg f)]
  have h2 : ‖(√(1 + (R ^ 2 + Z ^ 2 - (A * f) ^ 2)) - (A * f : ℝ) * I : ℂ)‖ ≤ 3 := by
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [sub_eq_add_neg, ← neg_mul, ← ofReal_neg, ← normSq_eq_norm_sq, normSq_add_mul_I,
      Real.sq_sqrt (by linarith)]
    linarith
  change ‖(A : ℂ) * (√(1 + (R ^ 2 + Z ^ 2 - (A * f) ^ 2)) - (A * f : ℝ) * I)‖ ≤ 3
  rw [norm_mul, norm_real, Real.norm_of_nonneg hA0.le]
  nlinarith [norm_nonneg (√(1 + (R ^ 2 + Z ^ 2 - (A * f) ^ 2)) - (A * f : ℝ) * I : ℂ)]

/-- The angle of a covector across the circle, with the imaginary part of the strand. -/
private noncomputable def angle (R Z φ : ℝ) : ℂ :=
  φ + Real.arsinh (Z * Real.cos φ - R * Real.sin φ) * I

/-- Cosine and sine of the angle. -/
private theorem trig_angle (R Z φ : ℝ) :
    let M : ℂ := √(1 + (Z * Real.cos φ - R * Real.sin φ) ^ 2) -
      (R * Real.cos φ + Z * Real.sin φ : ℝ) * I
    cos (angle R Z φ) = M * cos φ + R * I ∧ sin (angle R Z φ) = M * sin φ + Z * I := by
  intro M
  have h1 := sin_sq_add_cos_sq (φ : ℂ)
  constructor
  · rw [angle, cos_add_mul_I, ← ofReal_cosh, ← ofReal_sinh, Real.cosh_arsinh, Real.sinh_arsinh]
    simp only [M]
    push_cast
    linear_combination R * I * h1
  · rw [angle, sin_add_mul_I, ← ofReal_cosh, ← ofReal_sinh, Real.cosh_arsinh, Real.sinh_arsinh]
    simp only [M]
    push_cast
    linear_combination Z * I * h1

section

variable {R Z a b σ η : ℝ} (φ : ℝ)

/-- Covectors across a curve near the circle are nearly across the circle. -/
private theorem abs_tilt_le (h1 : |R - 1| ≤ 1 / 2) (h3 : |a| ≤ η * |σ|) (h4 : |b| ≤ η * |σ|) :
    |tilt R a b φ| ≤ 4 * η * |σ| := by
  have hR : 1 / 2 ≤ R := by linarith [(abs_le.1 h1).1]
  rw [tilt, abs_div, abs_neg, abs_of_pos (by linarith : 0 < R), div_le_iff₀ (by linarith)]
  have h5 := abs_add_le (a * Real.cos φ) (b * Real.sin φ)
  rw [abs_mul, abs_mul] at h5
  have h6 := mul_le_mul h3 (Real.abs_cos_le_one φ) (abs_nonneg _) ((abs_nonneg a).trans h3)
  have h7 := mul_le_mul h4 (Real.abs_sin_le_one φ) (abs_nonneg _) ((abs_nonneg a).trans h3)
  nlinarith [mul_le_mul_of_nonneg_left hR ((abs_nonneg a).trans h3)]

/-- Near the unit circle the angle stays away from the branch points of the sine. -/
private theorem bounds_angle (h1 : |R - 1| ≤ 1 / 1000) (h2 : |Z| ≤ 1 / 1000) :
    3 / 4 ≤ ‖cos (angle R Z φ)‖ ∧ ‖sin (angle R Z φ)‖ ≤ 3 ∧ ‖exp (-(angle R Z φ * I))‖ ≤ 5 := by
  set g := Z * Real.cos φ - R * Real.sin φ
  have h3 : |g + Real.sin φ| ≤ 1 / 500 := by
    have h4 := abs_sub (Z * Real.cos φ) ((R - 1) * Real.sin φ)
    have h5 := mul_le_mul h2 (Real.abs_cos_le_one φ) (abs_nonneg _) (by norm_num)
    have h6 := mul_le_mul h1 (Real.abs_sin_le_one φ) (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_mul] at h4
    rw [show g + Real.sin φ = Z * Real.cos φ - (R - 1) * Real.sin φ by simp only [g]; ring]
    linarith
  have h4 : |g| ≤ 1002 / 1000 := by
    have h5 := abs_add_le (g + Real.sin φ) (-Real.sin φ)
    rw [add_neg_cancel_right, abs_neg] at h5
    linarith [Real.abs_sin_le_one φ]
  have h5 : √(1 + g ^ 2) ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
  have h6 := Real.sin_sq_add_cos_sq φ
  have hx : angle R Z φ = φ + Real.arsinh g * I := rfl
  have h7 : cos (angle R Z φ) = (Real.cos φ * √(1 + g ^ 2) : ℝ) + (-(Real.sin φ * g) : ℝ) * I := by
    rw [hx, cos_add_mul_I, ← ofReal_cosh, ← ofReal_sinh, Real.cosh_arsinh, Real.sinh_arsinh]
    push_cast
    ring
  have h8 : sin (angle R Z φ) = (Real.sin φ * √(1 + g ^ 2) : ℝ) + (Real.cos φ * g : ℝ) * I := by
    rw [hx, sin_add_mul_I, ← ofReal_cosh, ← ofReal_sinh, Real.cosh_arsinh, Real.sinh_arsinh]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h9 : |(g + Real.sin φ) * (g - Real.sin φ)| ≤ 1 / 500 * 3 := by
      rw [abs_mul]
      exact mul_le_mul h3 (by linarith [abs_sub g (Real.sin φ), Real.abs_sin_le_one φ])
        (abs_nonneg _) (by norm_num)
    rw [h7, ← normSq_eq_norm_sq, normSq_add_mul_I, mul_pow, h5, neg_sq, mul_pow]
    have h10 : Real.cos φ ^ 2 * (1 + g ^ 2) + Real.sin φ ^ 2 * g ^ 2 =
        1 + (g + Real.sin φ) * (g - Real.sin φ) := by linear_combination (1 + g ^ 2) * h6
    rw [h10]
    linarith [(abs_le.1 h9).1]
  · refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [h8, ← normSq_eq_norm_sq, normSq_add_mul_I, mul_pow, h5]
    nlinarith [sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2]
  · rw [norm_exp]
    have h9 : (-(angle R Z φ * I)).re = Real.arsinh g := by simp [angle, g]
    rw [h9, Real.exp_arsinh]
    have h10 : √(1 + g ^ 2) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by
      nlinarith [sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2]⟩
    linarith [le_abs_self g]

end

/-- The principal square root is at least as near to one as its square. -/
private theorem norm_exp_log_half_sub_one_le {w : ℂ} (hw : w ≠ 0) :
    ‖exp (log w / 2) - 1‖ ≤ ‖w - 1‖ := by
  have h1 : (exp (log w / 2) - 1) * (exp (log w / 2) + 1) = w - 1 := by
    linear_combination (exp_nat_mul (log w / 2) 2).symm.trans
      ((congrArg exp (by push_cast; ring)).trans (exp_log hw))
  have h2 : 0 ≤ (exp (log w / 2)).re := by
    rw [exp_re, div_ofNat_im, log_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [neg_pi_lt_arg w]) (by linarith [arg_le_pi w]))
  have h3 : 1 ≤ ‖exp (log w / 2) + 1‖ := by
    refine le_trans ?_ (re_le_norm _)
    simpa using h2
  rw [← h1, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) h3

/-- A path of complex numbers near a path of sines is a path of sines. -/
private theorem exists_sin_eq {X : Type*} [TopologicalSpace X] {x S : X → ℂ} (hx : Continuous x)
    (hS : Continuous S) (h1 : ∀ t, 1 / 2 ≤ ‖cos (x t)‖) (h2 : ∀ t, ‖sin (x t)‖ ≤ 3)
    (h3 : ∀ t, ‖exp (-(x t * I))‖ ≤ 5) (h4 : ∀ t, ‖S t - sin (x t)‖ ≤ 1 / 150) :
    ∃ y : X → ℂ, Continuous y ∧ ∀ t, sin (y t) = S t ∧ ‖y t - x t‖ ≤ 113 * ‖S t - sin (x t)‖ := by
  -- a root of `1 - S ^ 2`
  set η : X → ℂ := fun t => -((S t - sin (x t)) * (S t + sin (x t)) / cos (x t) ^ 2)
  set c : X → ℂ := fun t => cos (x t) * exp (log (1 + η t) / 2)
  have h0 (t : X) : cos (x t) ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le (h1 t))
  have h5 (t : X) : ‖S t + sin (x t)‖ ≤ 7 := by
    have := norm_add_le (S t - sin (x t)) (2 * sin (x t))
    rw [show S t - sin (x t) + 2 * sin (x t) = S t + sin (x t) by ring, norm_mul,
      RCLike.norm_ofNat] at this
    linarith [h2 t, h4 t]
  have h6 (t : X) : ‖cos (x t)‖ * ‖η t‖ ≤ 14 * ‖S t - sin (x t)‖ := by
    have h7 : ‖cos (x t)‖ * ‖η t‖ = ‖S t - sin (x t)‖ * ‖S t + sin (x t)‖ / ‖cos (x t)‖ := by
      have := norm_ne_zero_iff.2 (h0 t)
      simp only [η, norm_neg, norm_div, norm_mul, norm_pow]
      field_simp
    rw [h7, div_le_iff₀ (one_half_pos.trans_le (h1 t))]
    nlinarith [mul_le_mul_of_nonneg_left (h5 t) (norm_nonneg (S t - sin (x t))),
      mul_le_mul_of_nonneg_left (h1 t) (norm_nonneg (S t - sin (x t)))]
  have hη (t : X) : ‖η t‖ < 1 := by nlinarith [h6 t, h4 t, h1 t, norm_nonneg (η t)]
  have hη' (t : X) : 1 + η t ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one (hη t))
  have hc (t : X) : c t ^ 2 + S t ^ 2 = 1 := by
    have h7 : exp (log (1 + η t) / 2) ^ 2 = 1 + η t := by
      rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, exp_log (hη' t)]
    have h8 : cos (x t) ^ 2 * η t = -((S t - sin (x t)) * (S t + sin (x t))) := by
      have := h0 t
      simp only [η]
      field_simp
    rw [mul_pow, h7]
    linear_combination h8 + sin_sq_add_cos_sq (x t)
  have hc' (t : X) : ‖c t - cos (x t)‖ ≤ 14 * ‖S t - sin (x t)‖ := by
    refine le_trans ?_ (h6 t)
    rw [show c t - cos (x t) = cos (x t) * (exp (log (1 + η t) / 2) - 1) by simp only [c]; ring,
      norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa using norm_exp_log_half_sub_one_le (hη' t)
  -- the logarithm of `c + S * I`
  set ζ : X → ℂ := fun t => (c t + S t * I) * exp (-(x t * I)) - 1
  have hζ (t : X) : ‖ζ t‖ ≤ 75 * ‖S t - sin (x t)‖ := by
    have h7 : ζ t = (c t - cos (x t) + (S t - sin (x t)) * I) * exp (-(x t * I)) := by
      have h8 : exp (x t * I) * exp (-(x t * I)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      simp only [ζ]
      rw [exp_mul_I] at h8
      linear_combination h8
    rw [h7, norm_mul]
    have h8 := norm_add_le (c t - cos (x t)) ((S t - sin (x t)) * I)
    rw [norm_mul, norm_I, mul_one] at h8
    nlinarith [hc' t, h3 t, mul_le_mul (h8.trans (add_le_add_left (hc' t) _)) (h3 t)
      (norm_nonneg _) (by positivity)]
  have hζ' (t : X) : ‖ζ t‖ ≤ 1 / 2 := by linarith [hζ t, h4 t]
  have hηc : Continuous η := by
    simp only [η]
    fun_prop (disch := exact fun t => pow_ne_zero 2 (h0 t))
  have hcc : Continuous c := (continuous_cos.comp hx).mul (continuous_exp.comp
    ((Continuous.clog (by fun_prop) fun t => mem_slitPlane_of_norm_lt_one (hη t)).div_const 2))
  have hζc : Continuous ζ := by fun_prop
  refine ⟨fun t => x t - log (1 + ζ t) * I, hx.sub ((Continuous.clog (by fun_prop) fun t =>
    mem_slitPlane_of_norm_lt_one ((hζ' t).trans_lt one_half_lt_one)).mul continuous_const),
    fun t => ⟨?_, ?_⟩⟩
  · have h7 : 1 + ζ t ≠ 0 := slitPlane_ne_zero
      (mem_slitPlane_of_norm_lt_one ((hζ' t).trans_lt one_half_lt_one))
    have h8 : exp ((x t - log (1 + ζ t) * I) * I) = c t + S t * I := by
      rw [show (x t - log (1 + ζ t) * I) * I = x t * I + log (1 + ζ t) by
        linear_combination -log (1 + ζ t) * I_mul_I, exp_add, exp_log h7]
      simp only [ζ, add_sub_cancel]
      rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    have h9 : exp (-(x t - log (1 + ζ t) * I) * I) = c t - S t * I := by
      rw [neg_mul, exp_neg, h8]
      refine inv_eq_of_mul_eq_one_right ?_
      linear_combination hc t - S t ^ 2 * I_sq
    rw [Complex.sin, h8, h9]
    linear_combination -S t * I_sq
  · rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_I, mul_one]
    linarith [norm_log_one_add_half_le_self (hζ' t), hζ t, norm_nonneg (S t - sin (x t))]

/-- The angles of the covectors across a curve near the unit circle. -/
private theorem exists_angles {R Z a b σ : ℝ → ℝ} {η : ℝ} (hR : Continuous R) (hZ : Continuous Z)
    (ha : Continuous a) (hb : Continuous b) (hη : η ≤ 1 / 1000) (h1 : ∀ θ, |R θ - 1| ≤ η)
    (h2 : ∀ θ, |Z θ| ≤ η) (h3 : ∀ θ, |a θ| ≤ η * |σ θ|) (h4 : ∀ θ, |b θ| ≤ η * |σ θ|)
    (h5 : ∀ θ, |σ θ| ≤ 1) :
    ∃ (Λ : ℝ × ℝ → ℂ) (Ψ : ℝ × ℝ → ℝ), Continuous Λ ∧ Continuous Ψ ∧
      ∀ (θ φ : ℝ) (p : Space), HasAngle θ φ p → ⟪(!₂[a θ * Real.cos θ - R θ * Real.sin θ,
        a θ * Real.sin θ + R θ * Real.cos θ, b θ] : Space), p⟫ = 0 →
        ∀ w, w = quadricPoint (cyl (R θ, Z θ) θ, p) →
          w 2 = sin (Λ (θ, φ)) ∧
          ‖Λ (θ, φ) - angle (R θ) (Z θ) φ‖ ≤ 15000 * η ^ 2 * |σ θ| ∧
          w 0 + w 1 * I ≠ 0 ∧ w 0 - w 1 * I ≠ 0 ∧
          w 0 + w 1 * I = (‖w 0 + w 1 * I‖ / ‖w 0 - w 1 * I‖ : ℝ) * (w 0 - w 1 * I) *
            exp (2 * Ψ (θ, φ) * I) ∧
          |Ψ (θ, φ) - θ| ≤ 200 * η * |σ θ| ∧
          (σ θ = 0 → ‖w 0 + w 1 * I‖ = ‖w 0 - w 1 * I‖) := by
  have h0 : 0 ≤ η := (abs_nonneg _).trans (h2 0)
  have hR0 (θ : ℝ) : R θ ≠ 0 := by linarith [(abs_le.1 (h1 θ)).1]
  set β : ℝ × ℝ → ℝ := fun x => tilt (R x.1) (a x.1) (b x.1) x.2
  set P : ℝ × ℝ → ℂ := fun x => factor (R x.1) (Z x.1) (β x) x.2
  have hβ : Continuous β := by
    simp only [β, tilt]
    fun_prop (disch := exact fun x => hR0 _)
  have hP : Continuous P := by
    simp only [P, factor]
    fun_prop (disch := exact fun x => (by positivity))
  have hRZ (θ : ℝ) : R θ ^ 2 + Z θ ^ 2 ≤ 4 := by
    nlinarith [abs_le.1 ((h1 θ).trans hη), abs_le.1 ((h2 θ).trans hη)]
  have hβ1 (x) : |β x| ≤ 4 * η * |σ x.1| :=
    abs_tilt_le _ ((h1 _).trans (by linarith)) (h3 _) (h4 _)
  have hσ (x : ℝ × ℝ) : η * |σ x.1| ≤ 1 / 1000 := by
    nlinarith [h5 x.1, abs_nonneg (σ x.1)]
  have hβ2 (x) : 7 * β x ^ 2 ≤ 112 * η ^ 2 * |σ x.1| := by
    have h6 := sq_le_sq' (abs_le.1 (hβ1 x)).1 (abs_le.1 (hβ1 x)).2
    have h7 : |σ x.1| ^ 2 ≤ |σ x.1| := by nlinarith [h5 x.1, abs_nonneg (σ x.1)]
    nlinarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg η)]
  have hβ3 (x) : 7 * β x ^ 2 ≤ 1 / 1000 := by
    refine (hβ2 x).trans ?_
    nlinarith [hσ x, abs_nonneg (σ x.1)]
  have hM (x : ℝ × ℝ) := norm_factor_sub_le (hRZ x.1) (β x) x.2
  have htrig (x : ℝ × ℝ) := trig_angle (R x.1) (Z x.1) x.2
  have hS (x : ℝ × ℝ) : ‖P x * sin x.2 + Z x.1 * I - sin (angle (R x.1) (Z x.1) x.2)‖ ≤
      7 * β x ^ 2 := by
    rw [(htrig x).2, add_sub_add_right_eq_sub, ← sub_mul, norm_mul, ← ofReal_sin, norm_real]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)).trans (hM x)
  have hC (x : ℝ × ℝ) : ‖P x * cos x.2 + R x.1 * I - cos (angle (R x.1) (Z x.1) x.2)‖ ≤
      7 * β x ^ 2 := by
    rw [(htrig x).1, add_sub_add_right_eq_sub, ← sub_mul, norm_mul, ← ofReal_cos, norm_real]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hM x)
  have hang (x : ℝ × ℝ) := bounds_angle x.2 ((h1 x.1).trans hη) ((h2 x.1).trans hη)
  have hangle : Continuous fun x : ℝ × ℝ => angle (R x.1) (Z x.1) x.2 :=
    (continuous_ofReal.comp continuous_snd).add ((continuous_ofReal.comp
      (Real.continuous_arsinh.comp (by fun_prop))).mul continuous_const)
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_sin_eq hangle
    (S := fun x => P x * sin x.2 + Z x.1 * I) (by fun_prop)
    (fun x => by linarith [(hang x).1]) (fun x => (hang x).2.1) (fun x => (hang x).2.2)
    fun x => (hS x).trans ((hβ3 x).trans (by norm_num))
  -- the two other coordinates
  set W : ℝ × ℝ → ℂ := fun x => P x * (cos x.2 - β x * I) + R x.1 * I
  have hPβ (x) : ‖P x * (β x * I)‖ ≤ 12 * η * |σ x.1| := by
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_real]
    exact (mul_le_mul (norm_factor_le (hRZ x.1) _ _) (hβ1 x) (abs_nonneg _) (by norm_num)).trans_eq
      (by ring)
  have hW (x) : 1 / 4 ≤ ‖W x‖ := by
    have h6 := norm_sub_norm_le (cos (angle (R x.1) (Z x.1) x.2))
      (cos (angle (R x.1) (Z x.1) x.2) - W x)
    have h7 := norm_add_le (P x * cos x.2 + R x.1 * I - cos (angle (R x.1) (Z x.1) x.2))
      (-(P x * (β x * I)))
    rw [norm_neg, show P x * cos x.2 + R x.1 * I - cos (angle (R x.1) (Z x.1) x.2) +
      -(P x * (β x * I)) = W x - cos (angle (R x.1) (Z x.1) x.2) by simp only [W]; ring,
      norm_sub_rev] at h7
    rw [sub_sub_cancel] at h6
    linarith [(hang x).1, hPβ x, hC x, hβ3 x, hσ x]
  have hW0 (x) : W x ≠ 0 := norm_pos_iff.1 (by linarith [hW x])
  set ζ : ℝ × ℝ → ℂ := fun x => 2 * (P x * (β x * I)) / W x
  have hζ (x) : ‖ζ x‖ ≤ 96 * η * |σ x.1| := by
    rw [norm_div, norm_mul, RCLike.norm_ofNat, div_le_iff₀ (by linarith [hW x])]
    nlinarith [hPβ x, hW x, mul_nonneg h0 (abs_nonneg (σ x.1))]
  have hζ' (x) : ‖ζ x‖ ≤ 1 / 2 := by linarith [hζ x, hσ x]
  have hζc : Continuous ζ := by fun_prop (disch := exact hW0)
  refine ⟨Λ, fun x => x.1 + (log (1 + ζ x)).im / 2, hΛ, continuous_fst.add
    ((continuous_im.comp (Continuous.clog (by fun_prop) fun x => mem_slitPlane_of_norm_lt_one
      ((hζ' x).trans_lt one_half_lt_one))).div_const 2), fun θ φ p hp hp' w hw => ?_⟩
  obtain ⟨h6, h7, h8⟩ := quadricPoint_eq (hR0 θ) hp hp' hw
  have h9 : w 0 + w 1 * I = exp (θ * I) * (W (θ, φ) * (1 + ζ (θ, φ))) := by
    rw [h6, mul_one_add, mul_div_cancel₀ _ (hW0 _)]
    simp only [W]
    ring
  have h10 : w 0 - w 1 * I = exp (-(θ * I)) * W (θ, φ) := h7
  have h11 : 1 + ζ (θ, φ) ≠ 0 := slitPlane_ne_zero
    (mem_slitPlane_of_norm_lt_one ((hζ' _).trans_lt one_half_lt_one))
  have h12 : ‖w 0 + w 1 * I‖ = ‖W (θ, φ)‖ * ‖1 + ζ (θ, φ)‖ := by
    rw [h9, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_mul]
  have h13 : ‖w 0 - w 1 * I‖ = ‖W (θ, φ)‖ := by
    rw [h10, norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
  refine ⟨h8.trans (hΛ' (θ, φ)).1.symm, ?_, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · refine (hΛ' (θ, φ)).2.trans ?_
    linarith [hS (θ, φ), hβ2 (θ, φ), mul_nonneg (sq_nonneg η) (abs_nonneg (σ θ))]
  · rw [h9]
    exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (hW0 _) h11)
  · rw [h10]
    exact mul_ne_zero (exp_ne_zero _) (hW0 _)
  · rw [h12, h13, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 (hW0 _)), h9, h10]
    have h14 := norm_mul_exp_arg_mul_I (1 + ζ (θ, φ))
    have h15 : exp (2 * (θ + (log (1 + ζ (θ, φ))).im / 2 : ℝ) * I) =
        exp (θ * I) * exp (θ * I) * exp (arg (1 + ζ (θ, φ)) * I) := by
      rw [← exp_add, ← exp_add, log_im]
      congr 1
      push_cast
      ring
    have h16 : exp (-(θ * I)) * exp (θ * I) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [h15]
    linear_combination (-exp (θ * I) * W (θ, φ)) * h14 -
      ‖1 + ζ (θ, φ)‖ * W (θ, φ) * exp (θ * I) * exp (arg (1 + ζ (θ, φ)) * I) * h16
  · rw [add_sub_cancel_left, abs_div, abs_two]
    linarith [abs_im_le_norm (log (1 + ζ (θ, φ))), norm_log_one_add_half_le_self (hζ' (θ, φ)),
      hζ (θ, φ), mul_nonneg h0 (abs_nonneg (σ θ))]
  · have h14 : ζ (θ, φ) = 0 := norm_le_zero_iff.1 ((hζ _).trans_eq (by simp [h]))
    rw [h12, h13, h14, add_zero, norm_one, mul_one]

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- **The covectors of a thin knot in the quadric.**  The third coordinate is the sine of the angle
of the covector, up to an imaginary part that says on which strand it lies; the argument of the
quotient of the two others is twice the angle round the axis, exactly where the strands are parallel
to the circle. -/
theorem IsSteep.exists_quadric_angles (hm : 0 < m) {C : ℝ} (h : IsSteep m C ρ r z) {ε : ℝ}
    (hε : 0 < ε) (hε' : 1000 * m * C * ε < 1) (i : Fin n) :
    ∃ (Λ : ℝ × ℝ → ℂ) (Ψ : ℝ × ℝ → ℝ), Continuous Λ ∧
      Continuous Ψ ∧ ∀ (θ φ : ℝ) (p : Space), HasAngle θ φ p → ⟪deriv (point r z ε i) θ, p⟫ = 0 →
        ∀ w, w = quadricPoint (point r z ε i θ, p) →
          w 2 = sin (Λ (θ, φ)) ∧
          ‖Λ (θ, φ) - (φ + Real.arsinh ((1 + ε * (r i θ + z i θ * I)) * exp (-φ * I)).im * I)‖ ≤
            15000 * C ^ 2 * ε ^ 2 * |Real.sin (2 * m * θ)| ∧
          w 0 + w 1 * I ≠ 0 ∧ w 0 - w 1 * I ≠ 0 ∧
          w 0 + w 1 * I = (‖w 0 + w 1 * I‖ / ‖w 0 - w 1 * I‖ : ℝ) * (w 0 - w 1 * I) *
            exp (2 * Ψ (θ, φ) * I) ∧
          |Ψ (θ, φ) - θ| ≤ |Real.sin (2 * m * θ)| / (4 * m) ∧
          (Real.sin (2 * m * θ) = 0 → ‖w 0 + w 1 * I‖ = ‖w 0 - w 1 * I‖) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hC : 0 < C := (h.pos i 0).trans_le ((le_abs_self _).trans (h.abs_le i 0).1)
  have h1 : ε * C ≤ 1 / (1000 * m) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 {x y : ℝ} (hx : |x| ≤ C * y) : |ε * x| ≤ ε * C * y := by
    rw [abs_mul, abs_of_pos hε, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx hε.le
  have h3 {x : ℝ} (hx : |x| ≤ C) : |ε * x| ≤ ε * C := by simpa using h2 (y := 1) (by simpa)
  have hr := (h.contDiff_r i)
  have hz := (h.contDiff_z i)
  obtain ⟨Λ, Ψ, hΛ, hΨ, H⟩ := exists_angles (R := fun θ => 1 + ε * r i θ) (Z := fun θ => ε * z i θ)
    (a := fun θ => ε * deriv (r i) θ) (b := fun θ => ε * deriv (z i) θ)
    (σ := fun θ => Real.sin (2 * m * θ)) (η := ε * C) (continuous_const.add
      (continuous_const.mul hr.continuous)) (continuous_const.mul hz.continuous)
    (continuous_const.mul (hr.continuous_deriv (by simp)))
    (continuous_const.mul (hz.continuous_deriv (by simp)))
    (h1.trans (one_div_le_one_div_of_le (by norm_num) (by linarith)))
    (fun θ => by simpa using h3 (h.abs_le i θ).1) (fun θ => h3 (h.abs_le i θ).2)
    (fun θ => h2 (h.abs_deriv_le i θ).1) (fun θ => h2 (h.abs_deriv_le i θ).2)
    fun θ => Real.abs_sin_le_one _
  refine ⟨Λ, Ψ, hΛ, hΨ, fun θ φ p hp h0 w hw => ?_⟩
  rw [(hasDerivAt_point h.toIsConfLoop ε i θ).deriv] at h0
  obtain ⟨h4, h5, h6, h7, h8, h9, h10⟩ := H θ φ p hp h0 w hw
  refine ⟨h4, ?_, h6, h7, h8, h9.trans ?_, h10⟩
  · have h11 : ((1 + ε * (r i θ + z i θ * I)) * exp (-φ * I)).im =
        ε * z i θ * Real.cos φ - (1 + ε * r i θ) * Real.sin φ := by
      rw [exp_mul_I, cos_neg, sin_neg]
      simp [← ofReal_cos, ← ofReal_sin]
      ring
    rw [h11]
    exact h5.trans_eq (by ring)
  · rw [le_div_iff₀ (by positivity)]
    have h11 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 800 * m by positivity)
    have h12 : 1 / (1000 * m) * (800 * m) = (4 / 5 : ℝ) := by
      field_simp
      norm_num
    nlinarith [abs_nonneg (Real.sin (2 * m * θ)), mul_le_mul_of_nonneg_right (h11.trans_eq h12)
      (abs_nonneg (Real.sin (2 * m * θ)))]

end KnotContact.Thin
