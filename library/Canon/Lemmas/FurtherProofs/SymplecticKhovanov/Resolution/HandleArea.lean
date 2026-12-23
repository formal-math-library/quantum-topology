/-
The area form of a handle in polar coordinates.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Primitive
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The area of a handle

The forms that the potentials induce on the matrices of a handle give a form in the entry
`z = -r e ^ (i φ)` alone, as the factor of the mixed blocks is a square root of `z ^ 3 - η ^ 2 z`.
For small radii it is `dA + F dφ`; the area `F` between zero and `r` increases with `r`.

## Main definitions

* `SymplecticKhovanov.spanRadial`, `SymplecticKhovanov.spanAngular`: the parts of the form.
* `SymplecticKhovanov.IsSpanPotential η F A`: its potentials.

## Main results

* `SymplecticKhovanov.exists_isSpanPotential`: the potentials exist.
* `SymplecticKhovanov.im_spanForm`: the form in the complex coordinate.
-/

open Set Real
open scoped ContDiff ComplexConjugate

noncomputable section

namespace SymplecticKhovanov

/-- The norm of `r ^ 2 * e ^ (2 i φ) - η ^ 2`. -/
def spanNorm (η φ r : ℝ) : ℝ := √(η ^ 4 - 2 * η ^ 2 * r ^ 2 * cos (2 * φ) + r ^ 4)

/-- The area density in polar coordinates. -/
def spanDensity (η φ r : ℝ) : ℝ :=
  4 * r + 16 * r ^ 3 +
    2 * (η ^ 4 - 6 * η ^ 2 * r ^ 2 * cos (2 * φ) + 9 * r ^ 4) / spanNorm η φ r

/-- The radial part of the form. -/
def spanRadial (η φ r : ℝ) : ℝ :=
  -(4 * η ^ 2 * r * sin (2 * φ)) - 4 * η ^ 2 * r ^ 2 * sin (2 * φ) / spanNorm η φ r

/-- The angular part of the form. -/
def spanAngular (η φ r : ℝ) : ℝ :=
  2 * r ^ 2 + 4 * r ^ 4 - 4 * η ^ 2 * r ^ 2 * cos (2 * φ) +
    2 * r * (η ^ 4 - 4 * η ^ 2 * r ^ 2 * cos (2 * φ) + 3 * r ^ 4) / spanNorm η φ r

variable {η φ r : ℝ}

/-- The radicand is positive for small radii. -/
theorem spanNorm_radicand_pos (hr : r ^ 2 < η ^ 2) :
    0 < η ^ 4 - 2 * η ^ 2 * r ^ 2 * cos (2 * φ) + r ^ 4 := by
  have h1 := cos_le_one (2 * φ)
  have h2 : 0 < (η ^ 2 - r ^ 2) ^ 2 := pow_pos (sub_pos.2 hr) 2
  have h3 : 0 ≤ η ^ 2 * r ^ 2 * (1 - cos (2 * φ)) := mul_nonneg (by positivity) (sub_nonneg.2 h1)
  nlinarith

/-- The norm is positive for small radii. -/
theorem spanNorm_pos (hr : r ^ 2 < η ^ 2) : 0 < spanNorm η φ r :=
  Real.sqrt_pos.2 (spanNorm_radicand_pos hr)

/-- The square of the norm. -/
theorem spanNorm_sq (hr : r ^ 2 < η ^ 2) :
    spanNorm η φ r ^ 2 = η ^ 4 - 2 * η ^ 2 * r ^ 2 * cos (2 * φ) + r ^ 4 :=
  Real.sq_sqrt (spanNorm_radicand_pos hr).le

/-- The derivative of the norm in the angle. -/
theorem hasDerivAt_spanNorm_angle (hr : r ^ 2 < η ^ 2) :
    HasDerivAt (fun φ => spanNorm η φ r) (2 * η ^ 2 * r ^ 2 * sin (2 * φ) / spanNorm η φ r) φ := by
  have h1 : HasDerivAt (fun φ => η ^ 4 - 2 * η ^ 2 * r ^ 2 * cos (2 * φ) + r ^ 4)
      (4 * η ^ 2 * r ^ 2 * sin (2 * φ)) φ := by
    have h2 : HasDerivAt (fun φ : ℝ => cos (2 * φ)) (-sin (2 * φ) * (2 * 1)) φ :=
      ((hasDerivAt_id φ).const_mul 2).cos
    refine (((h2.const_mul (2 * η ^ 2 * r ^ 2)).const_sub (η ^ 4)).add_const (r ^ 4)).congr_deriv ?_
    ring
  refine (h1.sqrt (spanNorm_radicand_pos hr).ne').congr_deriv ?_
  rw [spanNorm]
  have := (Real.sqrt_pos.2 (spanNorm_radicand_pos (φ := φ) hr)).ne'
  field_simp
  ring

/-- The derivative of the norm in the radius. -/
theorem hasDerivAt_spanNorm_radius (hr : r ^ 2 < η ^ 2) :
    HasDerivAt (fun r => spanNorm η φ r)
      ((2 * r ^ 3 - 2 * η ^ 2 * r * cos (2 * φ)) / spanNorm η φ r) r := by
  have h1 : HasDerivAt (fun r => η ^ 4 - 2 * η ^ 2 * r ^ 2 * cos (2 * φ) + r ^ 4)
      (4 * r ^ 3 - 4 * η ^ 2 * r * cos (2 * φ)) r := by
    refine (((((hasDerivAt_pow 2 r).const_mul (2 * η ^ 2)).mul_const (cos (2 * φ))).const_sub
      (η ^ 4)).add (hasDerivAt_pow 4 r)).congr_deriv ?_
    norm_num
    ring
  refine (h1.sqrt (spanNorm_radicand_pos hr).ne').congr_deriv ?_
  rw [spanNorm]
  have := (Real.sqrt_pos.2 (spanNorm_radicand_pos (φ := φ) hr)).ne'
  field_simp
  ring

/-- The derivative of the density in the angle. -/
theorem hasDerivAt_spanDensity (hr : r ^ 2 < η ^ 2) :
    HasDerivAt (fun φ => spanDensity η φ r) (4 * η ^ 2 * r ^ 2 * sin (2 * φ) *
      (5 * η ^ 4 - 6 * η ^ 2 * r ^ 2 * cos (2 * φ) - 3 * r ^ 4) / spanNorm η φ r ^ 3) φ := by
  have h0 := (spanNorm_pos (φ := φ) hr).ne'
  have h1 : HasDerivAt (fun φ => 2 * (η ^ 4 - 6 * η ^ 2 * r ^ 2 * cos (2 * φ) + 9 * r ^ 4))
      (24 * η ^ 2 * r ^ 2 * sin (2 * φ)) φ := by
    have h2 : HasDerivAt (fun φ : ℝ => cos (2 * φ)) (-sin (2 * φ) * (2 * 1)) φ :=
      ((hasDerivAt_id φ).const_mul 2).cos
    refine ((((h2.const_mul (6 * η ^ 2 * r ^ 2)).const_sub (η ^ 4)).add_const
      (9 * r ^ 4)).const_mul 2).congr_deriv ?_
    ring
  refine ((h1.div (hasDerivAt_spanNorm_angle hr) h0).const_add (4 * r + 16 * r ^ 3)).congr_deriv ?_
  have h3 := spanNorm_sq (φ := φ) hr
  field_simp
  rw [h3]
  ring

/-- The derivative of the radial part in the angle. -/
theorem hasDerivAt_spanRadial (hr : r ^ 2 < η ^ 2) :
    HasDerivAt (fun φ => spanRadial η φ r) (-(8 * η ^ 2 * r * cos (2 * φ)) -
      8 * η ^ 2 * r ^ 2 * cos (2 * φ) / spanNorm η φ r +
        8 * η ^ 4 * r ^ 4 * sin (2 * φ) ^ 2 / spanNorm η φ r ^ 3) φ := by
  have h0 := (spanNorm_pos (φ := φ) hr).ne'
  have h2 : HasDerivAt (fun φ : ℝ => sin (2 * φ)) (cos (2 * φ) * (2 * 1)) φ :=
    ((hasDerivAt_id φ).const_mul 2).sin
  refine ((h2.const_mul (4 * η ^ 2 * r)).neg.sub ((h2.const_mul (4 * η ^ 2 * r ^ 2)).div
    (hasDerivAt_spanNorm_angle hr) h0)).congr_deriv ?_
  field_simp
  ring

/-- **The area.**  The exterior derivative of the form is the density. -/
theorem hasDerivAt_spanAngular (hr : r ^ 2 < η ^ 2) :
    HasDerivAt (fun r => spanAngular η φ r) (spanDensity η φ r + (-(8 * η ^ 2 * r * cos (2 * φ)) -
      8 * η ^ 2 * r ^ 2 * cos (2 * φ) / spanNorm η φ r +
        8 * η ^ 4 * r ^ 4 * sin (2 * φ) ^ 2 / spanNorm η φ r ^ 3)) r := by
  have h0 := (spanNorm_pos (φ := φ) hr).ne'
  have h1 : HasDerivAt (fun r => 2 * r ^ 2 + 4 * r ^ 4 - 4 * η ^ 2 * r ^ 2 * cos (2 * φ))
      (4 * r + 16 * r ^ 3 - 8 * η ^ 2 * r * cos (2 * φ)) r := by
    refine ((((hasDerivAt_pow 2 r).const_mul 2).add ((hasDerivAt_pow 4 r).const_mul 4)).sub
      (((hasDerivAt_pow 2 r).const_mul (4 * η ^ 2)).mul_const (cos (2 * φ)))).congr_deriv ?_
    norm_num
    ring
  have h2 : HasDerivAt (fun r => 2 * r * (η ^ 4 - 4 * η ^ 2 * r ^ 2 * cos (2 * φ) + 3 * r ^ 4))
      (2 * η ^ 4 - 24 * η ^ 2 * r ^ 2 * cos (2 * φ) + 30 * r ^ 4) r := by
    refine (((hasDerivAt_id r).const_mul 2).mul ((((hasDerivAt_pow 2 r).const_mul
      (4 * η ^ 2)).mul_const (cos (2 * φ))).const_sub (η ^ 4) |>.add
        ((hasDerivAt_pow 4 r).const_mul 3))).congr_deriv ?_
    norm_num
    ring
  refine (h1.add (h2.div (hasDerivAt_spanNorm_radius hr) h0)).congr_deriv ?_
  have h3 := spanNorm_sq (φ := φ) hr
  have h4 : sin (2 * φ) ^ 2 = 1 - cos (2 * φ) ^ 2 := sin_sq _
  rw [spanDensity]
  field_simp
  linear_combination (12 * r ^ 4 - 4 * η ^ 2 * r ^ 2 * cos (2 * φ)) * h3 - 8 * η ^ 4 * r ^ 4 * h4

/-- For small radii the density is close to `2 * η ^ 2`. -/
theorem spanDensity_mem (hη : 0 < η) (hη' : η ≤ 1) (hr : |r| ≤ η ^ 2 / 16) :
    spanDensity η φ r ∈ Icc (3 / 2 * η ^ 2) (5 / 2 * η ^ 2) := by
  have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη'
  have h2 : 0 < η ^ 2 := by positivity
  have hr2 : r ^ 2 ≤ η ^ 2 * η ^ 2 / 256 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg r]
  have hr3 : r ^ 2 ≤ η ^ 2 / 256 := by nlinarith
  have hlt : r ^ 2 < η ^ 2 := by linarith
  have hD := spanNorm_pos (φ := φ) hlt
  have hDs := spanNorm_sq (φ := φ) hlt
  have hc := neg_one_le_cos (2 * φ)
  have hc' := cos_le_one (2 * φ)
  have hb : 0 ≤ η ^ 2 * r ^ 2 := by positivity
  have h5 : spanNorm η φ r ≤ η ^ 2 + r ^ 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hDs]
    nlinarith
  have h6 : η ^ 2 - r ^ 2 ≤ spanNorm η φ r := by
    refine abs_le_of_sq_le_sq' ?_ hD.le |>.2
    rw [hDs]
    nlinarith
  have h7 : |4 * r + 16 * r ^ 3| ≤ 3 / 8 * η ^ 2 := by
    have e : 4 * r + 16 * r ^ 3 = r * (4 + 16 * r ^ 2) := by ring
    rw [e, abs_mul, abs_of_pos (show 0 < 4 + 16 * r ^ 2 by positivity)]
    nlinarith [abs_nonneg r]
  have h8 := abs_le.1 h7
  have h9 : 15 / 8 * η ^ 2 ≤
      2 * (η ^ 4 - 6 * η ^ 2 * r ^ 2 * cos (2 * φ) + 9 * r ^ 4) / spanNorm η φ r := by
    rw [le_div_iff₀ hD]
    nlinarith
  have h10 : 2 * (η ^ 4 - 6 * η ^ 2 * r ^ 2 * cos (2 * φ) + 9 * r ^ 4) / spanNorm η φ r ≤
      17 / 8 * η ^ 2 := by
    rw [div_le_iff₀ hD]
    nlinarith
  rw [spanDensity]
  constructor <;> linarith

/-- Smooth functions with small values that agree with the variable near zero. -/
theorem exists_clamp {κ : ℝ} (hκ : 0 < κ) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ r, |χ r| ≤ κ) ∧
    ∀ r, |r| ≤ κ / 2 → χ r = r := by
  let b : ContDiffBump (0 : ℝ) := ⟨κ / 2, κ, by positivity, by linarith⟩
  refine ⟨fun r => r * b r, contDiff_id.mul b.contDiff, fun r => ?_, fun r hr => ?_⟩
  · beta_reduce
    rcases le_or_gt |r| κ with h | h
    · rw [abs_mul, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg r) b.le_one).trans h
    · rw [b.zero_of_le_dist (by simpa using h.le), mul_zero, abs_zero]
      exact hκ.le
  · beta_reduce
    rw [b.one_of_mem_closedBall (by simpa using hr), mul_one]

/-- The functions `F` and `A` of an angle and a radius are the potentials of the form: it is
`dA + F dφ` for small radii. -/
structure IsSpanPotential (η : ℝ) (F A : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ F
  contDiff_radial : ContDiff ℝ ∞ A
  exists_mean : ∃ K : ℝ × ℝ → ℝ, ContDiff ℝ ∞ K ∧ (∀ p, F p = p.2 * K p) ∧
    (∀ p, K p ∈ Icc (3 / 2 * η ^ 2) (5 / 2 * η ^ 2)) ∧ ∀ r, K (π, r) = K (0, r)
  deriv_pos : ∀ p, 0 < fderiv ℝ F p (0, 1)
  cos_mul_nonneg : ∀ φ, 0 ≤ sin φ → ∀ r ∈ Icc 0 (η ^ 2 / 32), 0 ≤ cos φ * fderiv ℝ F (φ, r) (1, 0)
  radial_eq_zero : ∀ φ, sin (2 * φ) = 0 → ∀ r, fderiv ℝ A (φ, r) (0, 1) = 0
  eq : ∀ φ, ∀ r ∈ Icc 0 (η ^ 2 / 32), ∀ a b,
    fderiv ℝ A (φ, r) (a, b) + F (φ, r) * a = spanRadial η φ r * b + spanAngular η φ r * a

/-- The partial derivative in the first variable. -/
theorem hasDerivAt_fst_of_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (x y : ℝ) :
    HasDerivAt (fun x => F (x, y)) (fderiv ℝ F (x, y) (1, 0)) x :=
  HasFDerivAt.comp_hasDerivAt_of_eq x (hF.differentiable (by simp) (x, y)).hasFDerivAt
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)) rfl

/-- The partial derivative in the second variable. -/
theorem hasDerivAt_snd_of_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (x y : ℝ) :
    HasDerivAt (fun y => F (x, y)) (fderiv ℝ F (x, y) (0, 1)) y :=
  HasFDerivAt.comp_hasDerivAt_of_eq y (hF.differentiable (by simp) (x, y)).hasFDerivAt
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)) rfl

/-- Integrals over the radius of smooth functions of both variables. -/
theorem hasFDerivAt_radialIntegral {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => ∫ ρ in (0 : ℝ)..p.2, f p.1 ρ) ∧
      (∀ p, fderiv ℝ (fun p : ℝ × ℝ => ∫ ρ in (0 : ℝ)..p.2, f p.1 ρ) p (0, 1) = f p.1 p.2) ∧
      ∀ φ r, HasDerivAt (fun r => fderiv ℝ (fun p : ℝ × ℝ => ∫ ρ in (0 : ℝ)..p.2, f p.1 ρ) (φ, r)
        (1, 0)) (deriv (fun φ => f φ r) φ) r := by
  set F : ℝ × ℝ → ℝ := fun p => ∫ ρ in (0 : ℝ)..p.2, f p.1 ρ with hF
  have h1 : ContDiff ℝ ∞ F := SeidelSmith.Transport.contDiff_integral_ends
    (f := fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.2) (r := fun _ => 0) (s := fun p => p.2)
    (hf.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop)) contDiff_const contDiff_snd
  have h2 : ∀ φ r, HasDerivAt (fun r => F (φ, r)) (f φ r) r := fun φ r =>
    ((hf.continuous.comp (f := fun ρ : ℝ => (φ, ρ)) (by fun_prop)).integral_hasStrictDerivAt 0
      r).hasDerivAt
  refine ⟨h1, fun p => (hasDerivAt_snd_of_contDiff h1 p.1 p.2).unique (h2 p.1 p.2), fun φ r => ?_⟩
  have h4 := SeidelSmith.Transport.hasDerivAt_fderiv_apply (f := fun q : ℝ × ℝ => F (q.2, q.1))
    (h1.comp (f := fun q : ℝ × ℝ => (q.2, q.1)) (by fun_prop)) (t := r) (fun φ => h2 φ r) φ 1
  simp only [fderiv_apply_one_eq_deriv] at h4
  exact h4.congr_of_eventuallyEq (.of_forall fun r =>
    (hasDerivAt_fst_of_contDiff h1 φ r).deriv.symm)

/-- **The form has potentials.** -/
theorem exists_isSpanPotential (hη : 0 < η) (hη' : η ≤ 1) : ∃ F A, IsSpanPotential η F A := by
  have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη'
  have hη0 : 0 < η ^ 2 := by positivity
  obtain ⟨χ, hχ, hχκ, hχr⟩ := exists_clamp (κ := η ^ 2 / 16) (by positivity)
  have hlt : ∀ r, χ r ^ 2 < η ^ 2 := fun r => by
    rw [← sq_abs]
    nlinarith [hχκ r, abs_nonneg (χ r)]
  have hχr' : ∀ r ∈ Icc 0 (η ^ 2 / 32), χ r = r := fun r hr =>
    hχr r (by rw [abs_of_nonneg hr.1]; linarith [hr.2])
  have hχ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => χ p.2 := hχ.comp contDiff_snd
  have hcos : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos (2 * p.1) := contDiff_cos.comp (by fun_prop)
  have hsin : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin (2 * p.1) := contDiff_sin.comp (by fun_prop)
  have hD : ContDiff ℝ ∞ fun p : ℝ × ℝ => spanNorm η p.1 (χ p.2) := by
    refine ContDiff.sqrt ?_ fun p => (spanNorm_radicand_pos (hlt p.2)).ne'
    fun_prop
  have hD0 : ∀ p : ℝ × ℝ, spanNorm η p.1 (χ p.2) ≠ 0 := fun p => (spanNorm_pos (hlt p.2)).ne'
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => spanDensity η p.1 (χ p.2) := by
    unfold spanDensity
    refine ContDiff.add (by fun_prop) (ContDiff.div (by fun_prop) hD hD0)
  have hα : ContDiff ℝ ∞ fun p : ℝ × ℝ => spanRadial η p.1 (χ p.2) := by
    unfold spanRadial
    refine ContDiff.sub (by fun_prop) (ContDiff.div (by fun_prop) hD hD0)
  obtain ⟨hF, hFr, hFφ⟩ := hasFDerivAt_radialIntegral (f := fun φ r => spanDensity η φ (χ r)) hw
  obtain ⟨hA, hAr, hAφ⟩ := hasFDerivAt_radialIntegral (f := fun φ r => spanRadial η φ (χ r)) hα
  set F : ℝ × ℝ → ℝ := fun p => ∫ ρ in (0 : ℝ)..p.2, spanDensity η p.1 (χ ρ)
  set A : ℝ × ℝ → ℝ := fun p => ∫ ρ in (0 : ℝ)..p.2, spanRadial η p.1 (χ ρ)
  have hF0 : ∀ φ, F (φ, 0) = 0 := fun φ => intervalIntegral.integral_same
  have hA0 : ∀ φ, A (φ, 0) = 0 := fun φ => intervalIntegral.integral_same
  have hF0' : ∀ φ, fderiv ℝ F (φ, 0) (1, 0) = 0 := fun φ =>
    (hasDerivAt_fst_of_contDiff hF φ 0).unique ((hasDerivAt_const φ 0).congr_of_eventuallyEq
      (.of_forall hF0))
  have hA0' : ∀ φ, fderiv ℝ A (φ, 0) (1, 0) = 0 := fun φ =>
    (hasDerivAt_fst_of_contDiff hA φ 0).unique ((hasDerivAt_const φ 0).congr_of_eventuallyEq
      (.of_forall hA0))
  refine ⟨F, A, hF, hA, ⟨fun p => ∫ x in (0 : ℝ)..1, spanDensity η p.1 (χ (p.2 * x)),
    contDiff_intervalIntegral_of_contDiff
      (ψ := fun (p : ℝ × ℝ) x => spanDensity η p.1 (χ (p.2 * x)))
      (hw.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2 * q.2)) (by fun_prop)), fun p => ?_,
    fun p => ?_, fun r => ?_⟩, fun p => ?_, fun φ hφ r hr => ?_, fun φ hφ r => ?_,
    fun φ r hr a b => ?_⟩
  · rw [intervalIntegral.mul_integral_comp_mul_left (f := fun ρ => spanDensity η p.1 (χ ρ))]
    simp [F]
  · have hc : Continuous fun x => spanDensity η p.1 (χ (p.2 * x)) :=
      hw.continuous.comp (f := fun x : ℝ => (p.1, p.2 * x)) (by fun_prop)
    have h1 := fun x => spanDensity_mem (φ := p.1) hη hη' (hχκ (p.2 * x))
    constructor
    · simpa using intervalIntegral.integral_mono (μ := MeasureTheory.volume) (zero_le_one' ℝ)
        (intervalIntegrable_const (c := 3 / 2 * η ^ 2)) (hc.intervalIntegrable 0 1)
        fun x => (h1 x).1
    · simpa using intervalIntegral.integral_mono (μ := MeasureTheory.volume) (zero_le_one' ℝ)
        (hc.intervalIntegrable 0 1) (intervalIntegrable_const (c := 5 / 2 * η ^ 2))
        fun x => (h1 x).2
  · simp [spanDensity, spanNorm]
  · rw [hFr]
    exact (by positivity : 0 < 3 / 2 * η ^ 2).trans_le (spanDensity_mem hη hη' (hχκ _)).1
  · have h1 : MonotoneOn (fun r => cos φ * fderiv ℝ F (φ, r) (1, 0)) (Icc 0 (η ^ 2 / 32)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun r _ => ((hFφ φ r).const_mul _).continuousAt.continuousWithinAt)
        (fun r _ => ((hFφ φ r).const_mul _).differentiableAt.differentiableWithinAt) fun r hr => ?_
      have hr' := interior_subset hr
      have h2 := hlt r
      rw [hχr' r hr'] at h2
      rw [((hFφ φ r).const_mul _).deriv, hχr' r hr', (hasDerivAt_spanDensity h2).deriv, sin_two_mul]
      have h3 : 0 ≤ 5 * η ^ 4 - 6 * η ^ 2 * r ^ 2 * cos (2 * φ) - 3 * r ^ 4 := by
        have h4 : r ^ 2 ≤ η ^ 2 / 2 := by nlinarith [hr'.1, hr'.2]
        have h5 : η ^ 2 * r ^ 2 * cos (2 * φ) ≤ η ^ 2 * r ^ 2 :=
          mul_le_of_le_one_right (by positivity) (cos_le_one _)
        nlinarith [sq_nonneg r]
      have h4 := spanNorm_pos (φ := φ) h2
      have h5 : cos φ * (4 * η ^ 2 * r ^ 2 * (2 * sin φ * cos φ) *
          (5 * η ^ 4 - 6 * η ^ 2 * r ^ 2 * cos (2 * φ) - 3 * r ^ 4) / spanNorm η φ r ^ 3) =
        8 * η ^ 2 * r ^ 2 * cos φ ^ 2 * sin φ *
          (5 * η ^ 4 - 6 * η ^ 2 * r ^ 2 * cos (2 * φ) - 3 * r ^ 4) / spanNorm η φ r ^ 3 := by ring
      rw [h5]
      positivity
    have h2 := h1 ⟨le_rfl, by positivity⟩ hr hr.1
    simpa only [hF0', mul_zero] using h2
  · rw [hAr]
    simp [spanRadial, hφ]
  · have h1 : fderiv ℝ A (φ, r) (1, 0) + F (φ, r) = spanAngular η φ r := by
      have h2 : ∀ r ∈ Icc 0 (η ^ 2 / 32), HasDerivAt (fun r => spanAngular η φ r)
          (deriv (fun φ => spanRadial η φ (χ r)) φ + fderiv ℝ F (φ, r) (0, 1)) r := fun r hr => by
        have h3 := hlt r
        rw [hFr, hχr' r hr, (hasDerivAt_spanRadial (hχr' r hr ▸ h3)).deriv, add_comm]
        exact hasDerivAt_spanAngular (hχr' r hr ▸ h3)
      refine eq_of_has_deriv_right_eq (fun r hr =>
        ((hAφ φ r).add (hasDerivAt_snd_of_contDiff hF φ r)).hasDerivWithinAt) (fun r hr => ?_)
        (fun r _ => ((hAφ φ r).add (hasDerivAt_snd_of_contDiff hF φ
          r)).continuousAt.continuousWithinAt) (fun r _ => ?_) ?_ r hr
      · exact (h2 r (Ico_subset_Icc_self hr)).hasDerivWithinAt
      · exact (h2 r (by assumption)).continuousAt.continuousWithinAt
      · simp [hA0', hF0, spanAngular]
    have h2 : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by simp
    rw [h2, map_add, map_smul, map_smul, hAr, ← h1]
    simp only [hχr' r hr, smul_eq_mul]
    ring

/-- The form at the point `z` and the vector `z'` in polar coordinates. -/
theorem im_spanForm {a b : ℝ} (hr : 0 ≤ r) (hrη : r ^ 2 < η ^ 2) {z z' : ℂ}
    (hz : z = -(r * Complex.exp (φ * Complex.I)))
    (hz' : z' = -((b + r * a * Complex.I) * Complex.exp (φ * Complex.I))) :
    2 * (conj z * z').im + 2 * (conj (z ^ 2 - η ^ 2) * (2 * z * z')).im +
      2 * (conj (z * (z ^ 2 - η ^ 2)) * ((3 * z ^ 2 - η ^ 2) * z')).im / ‖z * (z ^ 2 - η ^ 2)‖ =
        spanRadial η φ r * b + spanAngular η φ r * a := by
  set e := Complex.exp (φ * Complex.I) with he
  have he2 : e ^ 2 = cos (2 * φ) + sin (2 * φ) * Complex.I := by
    rw [he, ← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    push_cast
    ring_nf
  have he1 : conj e * e = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, he,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hc2 : conj e ^ 2 = cos (2 * φ) - sin (2 * φ) * Complex.I := by
    rw [← map_pow, he2, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have h1 : conj z * z' = r * (b + r * a * Complex.I) := by
    rw [hz, hz']
    simp only [map_neg, map_mul, Complex.conj_ofReal]
    linear_combination r * (b + r * a * Complex.I) * he1
  have h2 : conj (z ^ 2 - η ^ 2) * (2 * z * z') =
      2 * r * (b + r * a * Complex.I) * (r ^ 2 - η ^ 2 * e ^ 2) := by
    rw [hz, hz']
    simp only [map_neg, map_mul, map_sub, map_pow, Complex.conj_ofReal]
    linear_combination 2 * r ^ 3 * (b + r * a * Complex.I) * (conj e * e + 1) * he1
  have h3 : conj (z * (z ^ 2 - η ^ 2)) * ((3 * z ^ 2 - η ^ 2) * z') =
      r * (b + r * a * Complex.I) * (3 * r ^ 4 + η ^ 4 - η ^ 2 * r ^ 2 * conj e ^ 2 -
        3 * η ^ 2 * r ^ 2 * e ^ 2) := by
    rw [hz, hz']
    simp only [map_neg, map_mul, map_sub, map_pow, Complex.conj_ofReal]
    linear_combination r * (b + r * a * Complex.I) * (3 * r ^ 4 * (conj e * e) ^ 2 + η ^ 4 -
      η ^ 2 * r ^ 2 * conj e ^ 2 - 3 * η ^ 2 * r ^ 2 * e ^ 2 + 3 * r ^ 4 * (conj e * e + 1)) * he1
  have h4 : ‖z * (z ^ 2 - η ^ 2)‖ = r * spanNorm η φ r := by
    have h5 : z ^ 2 - η ^ 2 = ((r ^ 2 * cos (2 * φ) - η ^ 2 : ℝ) : ℂ) +
        ((r ^ 2 * sin (2 * φ) : ℝ) : ℂ) * Complex.I := by
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, hz]
      linear_combination (r : ℂ) ^ 2 * he2
    rw [norm_mul, h5, Complex.norm_add_mul_I, hz, norm_neg, norm_mul, he,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_of_nonneg hr, mul_one, spanNorm]
    congr 2
    linear_combination r ^ 4 * sin_sq_add_cos_sq (2 * φ)
  have him : ∀ {w : ℂ} {x y : ℝ}, w = x + y * Complex.I → w.im = y := by
    rintro _ x y rfl
    simp
  have h5 : (conj z * z').im = r ^ 2 * a := him (x := r * b) <| by
    rw [h1]
    push_cast
    ring
  have h6 : (conj (z ^ 2 - η ^ 2) * (2 * z * z')).im = 2 * r ^ 2 * a *
      (r ^ 2 - η ^ 2 * cos (2 * φ)) - 2 * r * b * η ^ 2 * sin (2 * φ) :=
    him (x := 2 * r * b * (r ^ 2 - η ^ 2 * cos (2 * φ)) + 2 * r ^ 2 * a * η ^ 2 * sin (2 * φ)) <| by
      rw [h2, he2]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
      linear_combination (-2 * r ^ 2 * a * η ^ 2 * (sin (2 * φ) : ℝ) : ℂ) * Complex.I_sq
  have h7 : (conj (z * (z ^ 2 - η ^ 2)) * ((3 * z ^ 2 - η ^ 2) * z')).im = r ^ 2 * a *
      (3 * r ^ 4 + η ^ 4 - 4 * η ^ 2 * r ^ 2 * cos (2 * φ)) -
        r * b * 2 * η ^ 2 * r ^ 2 * sin (2 * φ) :=
    him (x := r * b * (3 * r ^ 4 + η ^ 4 - 4 * η ^ 2 * r ^ 2 * cos (2 * φ)) +
      r ^ 2 * a * 2 * η ^ 2 * r ^ 2 * sin (2 * φ)) <| by
      rw [h3, he2, hc2]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
      linear_combination (-2 * r ^ 4 * a * η ^ 2 * (sin (2 * φ) : ℝ) : ℂ) * Complex.I_sq
  rw [h5, h6, h7, h4, spanRadial, spanAngular]
  have h8 := (spanNorm_pos (φ := φ) hrη).ne'
  rcases hr.eq_or_lt with rfl | hr
  · simp
  · field_simp
    ring

end SymplecticKhovanov
