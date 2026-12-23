/-
The growth of the integrand of a state integral.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.ContourStokes
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The growth of the integrand of a state integral

The logarithm of the size of the integrand is, up to a bounded number, a quadratic function in the
real and imaginary parts that is affine in the imaginary parts.  So the integrand is of the same
size at points that are close to each other, an integrable one grows at most polynomially, and this
also holds on all contours between two over which it is integrable.

## Main results

* `Supplements.StateIntegral.exists_norm_dilogIntegrand_le`: the size at points that are close.
* `Supplements.StateIntegral.exists_norm_le_lineWeight_pow_of_mem_Icc`: the growth between two
  contours.
-/

noncomputable section

open Complex Finset MeasureTheory

open scoped Matrix Real

namespace Supplements.StateIntegral

variable {ι : Type*} [Fintype ι] {φ : ℂ → ℂ} {S : Set ℂ} {C : ℝ}

/-- The function `φ` has the growth of a quantum dilogarithm on the set `S`: up to a bounded factor
it is `1` to the left of the imaginary axis and `exp (π i x ^ 2)` to the right of it. -/
def GrowsAsDilog (φ : ℂ → ℂ) (S : Set ℂ) (C : ℝ) : Prop :=
  ∀ x ∈ S, DifferentiableAt ℂ φ x ∧ φ x ≠ 0 ∧
    |Real.log ‖φ x‖ + 2 * π * (max x.re 0 * x.im)| ≤ C

/-- The integrand of a state integral with the function `φ` in place of the quantum dilogarithm. -/
def dilogIntegrand (φ : ℂ → ℂ) (A : Matrix ι ι ℝ) (B : ι → ℕ) (c x : ι → ℂ) : ℂ :=
  (∏ j, φ (x j) ^ B j) *
    exp (-(π * I * (x ⬝ᵥ A.map ofReal *ᵥ x)) + 2 * π * ∑ j, c j * x j)

/-- The logarithm of the size of the integrand at `t + i y`, up to a bounded number. -/
def growthExponent (A : Matrix ι ι ℝ) (B : ι → ℕ) (c : ι → ℂ) (t y : ι → ℝ) : ℝ :=
  ∑ j, -(2 * π * B j) * (max (t j) 0 * y j) + ∑ j, ∑ k, π * A j k * (t j * y k + y j * t k) +
    ∑ j, 2 * π * ((c j).re * t j - (c j).im * y j)

variable {A : Matrix ι ι ℝ} {B : ι → ℕ} {c : ι → ℂ}

/-- The growth exponent is affine in the imaginary parts. -/
theorem growthExponent_add_smul (t y y' : ι → ℝ) (κ : ℝ) :
    growthExponent A B c t (y + κ • (y' - y)) =
      (1 - κ) * growthExponent A B c t y + κ * growthExponent A B c t y' := by
  have h1 (f : ι → (ι → ℝ) → ℝ)
      (hf : ∀ j, f j (y + κ • (y' - y)) = (1 - κ) * f j y + κ * f j y') :
      ∑ j, f j (y + κ • (y' - y)) = (1 - κ) * ∑ j, f j y + κ * ∑ j, f j y' := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => hf j
  have h2 := h1 (fun j y => -(2 * π * B j) * (max (t j) 0 * y j)) fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have h3 := h1 (fun j y => ∑ k, π * A j k * (t j * y k + y j * t k)) fun j => by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have h4 := h1 (fun j y => 2 * π * ((c j).re * t j - (c j).im * y j)) fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  simp only [growthExponent, h2, h3, h4]
  ring

/-- The size of the exponential factor of the integrand. -/
theorem re_exponent (x : ι → ℂ) :
    (-(π * I * (x ⬝ᵥ A.map ofReal *ᵥ x)) + 2 * π * ∑ j, c j * x j).re =
      ∑ j, ∑ k, π * A j k * ((x j).re * (x k).im + (x j).im * (x k).re) +
        ∑ j, 2 * π * ((c j).re * (x j).re - (c j).im * (x j).im) := by
  rw [add_re, neg_re, show (2 * π * ∑ j, c j * x j : ℂ) = ((2 * π : ℝ) : ℂ) * ∑ j, c j * x j by
    push_cast; ring, re_ofReal_mul, re_sum, mul_sum, mul_assoc, re_ofReal_mul, I_mul_re, mul_neg,
    neg_neg, dotProduct, im_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec, dotProduct, mul_sum, im_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Matrix.map_apply, mul_im, mul_re, ofReal_re, ofReal_im]
  ring

/-- The size of the integrand. -/
theorem norm_dilogIntegrand_bounds (h : GrowsAsDilog φ S C) {x : ι → ℂ} (hx : ∀ j, x j ∈ S) :
    let E := growthExponent A B c (fun j => (x j).re) fun j => (x j).im
    let K := ∑ j, B j * C
    Real.exp (E - K) ≤ ‖dilogIntegrand φ A B c x‖ ∧
      ‖dilogIntegrand φ A B c x‖ ≤ Real.exp (E + K) := by
  intro E K
  have h1 (j : ι) : ‖φ (x j) ^ B j‖ = Real.exp (B j * Real.log ‖φ (x j)‖) := by
    rw [norm_pow, mul_comm, Real.exp_mul, Real.exp_log (norm_pos_iff.2 (h _ (hx j)).2.1),
      Real.rpow_natCast]
  have h2 : ‖dilogIntegrand φ A B c x‖ =
      Real.exp (E + ∑ j, B j * (Real.log ‖φ (x j)‖ + 2 * π * (max (x j).re 0 * (x j).im))) := by
    rw [dilogIntegrand, norm_mul, norm_prod, norm_exp, re_exponent]
    simp only [h1]
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    have h3 : ∑ j, (B j : ℝ) * Real.log ‖φ (x j)‖ =
        ∑ j, -(2 * π * B j) * (max (x j).re 0 * (x j).im) +
          ∑ j, B j * (Real.log ‖φ (x j)‖ + 2 * π * (max (x j).re 0 * (x j).im)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h3]
    simp only [E, growthExponent]
    ring
  have h3 : |∑ j, B j * (Real.log ‖φ (x j)‖ + 2 * π * (max (x j).re 0 * (x j).im))| ≤ K := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h _ (hx j)).2.2 (Nat.cast_nonneg _)
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  rw [h2]
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

/-- How fast the growth exponent changes at most. -/
def growthConst (A : Matrix ι ι ℝ) (B : ι → ℕ) (c : ι → ℂ) : ℝ :=
  ∑ j, 2 * π * B j * 3 + ∑ j, ∑ k, π * |A j k| * 6 + ∑ j, 2 * π * (|(c j).re| + |(c j).im|)

/-- The growth exponent changes by a bounded amount over a distance that is the inverse of the
distance from the origin. -/
theorem abs_growthExponent_sub_le {t y t' y' : ι → ℝ} {R r : ℝ} (hR : 1 ≤ R) (hr : 0 ≤ r)
    (hr' : r ≤ 1) (h : ∀ j, |t j| ≤ R ∧ |y j| ≤ R ∧ |t' j - t j| ≤ r ∧ |y' j - y j| ≤ r) :
    |growthExponent A B c t' y' - growthExponent A B c t y| ≤ growthConst A B c * (R * r) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have key {a b a' b' : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) (ha' : |a' - a| ≤ r) (hb' : |b' - b| ≤ r) :
      |a' * b' - a * b| ≤ 3 * (R * r) := by
    have h1 : a' * b' - a * b = (a' - a) * (b' - b) + (a' - a) * b + a * (b' - b) := by ring
    rw [h1]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have h2 := mul_le_mul ha' hb' (abs_nonneg _) hr
    have h3 := mul_le_mul ha' hb (abs_nonneg _) hr
    have h4 := mul_le_mul ha hb' (abs_nonneg _) hR0
    nlinarith
  have h1 : growthExponent A B c t' y' - growthExponent A B c t y =
      ∑ j, -(2 * π * B j) * (max (t' j) 0 * y' j - max (t j) 0 * y j) +
        ∑ j, ∑ k, π * A j k * ((t' j * y' k - t j * y k) + (y' j * t' k - y j * t k)) +
          ∑ j, 2 * π * ((c j).re * (t' j - t j) - (c j).im * (y' j - y j)) := by
    simp only [growthExponent, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    ring
  rw [h1, growthConst, add_mul, add_mul]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    obtain ⟨h2, h3, h4, h5⟩ := h j
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * π * (B j : ℝ)), mul_assoc _ 3]
    refine mul_le_mul_of_nonneg_left (key ?_ h3 ?_ h5) (by positivity)
    · rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans h2) hR0
    · exact (abs_max_sub_max_le_abs _ _ _).trans h4
  · rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    obtain ⟨h2, h3, h4, h5⟩ := h j
    obtain ⟨h2', h3', h4', h5'⟩ := h k
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, mul_assoc _ 6]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
    linarith [key h2 h3' h4 h5', key h3 h2' h5 h4']
  · rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    obtain ⟨h2, h3, h4, h5⟩ := h j
    rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_assoc _ (_ + _)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
    rw [abs_mul, abs_mul, add_mul]
    have h6 : r ≤ R * r := le_mul_of_one_le_left hr hR
    exact add_le_add (mul_le_mul_of_nonneg_left (h4.trans h6) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (h5.trans h6) (abs_nonneg _))

/-- The size of the integrand changes by a bounded factor over a distance that is the inverse of the
distance from the origin. -/
theorem exists_norm_dilogIntegrand_le (h : GrowsAsDilog φ S C) (A : Matrix ι ι ℝ) (B : ι → ℕ)
    (c : ι → ℂ) : ∃ M : ℝ, 0 < M ∧ ∀ (x x' : ι → ℂ) (R : ℝ), 1 ≤ R → (∀ j, x j ∈ S ∧ x' j ∈ S) →
      (∀ j, ‖x j‖ ≤ R ∧ ‖x' j - x j‖ ≤ R⁻¹) →
        ‖dilogIntegrand φ A B c x'‖ ≤ M * ‖dilogIntegrand φ A B c x‖ := by
  set K := ∑ j, B j * C
  refine ⟨Real.exp (growthConst A B c + 2 * K), Real.exp_pos _, fun x x' R hR hx h' => ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have h1 := (norm_dilogIntegrand_bounds (A := A) (B := B) (c := c) h fun j => (hx j).1).1
  have h2 := (norm_dilogIntegrand_bounds (A := A) (B := B) (c := c) h fun j => (hx j).2).2
  have h3 := abs_growthExponent_sub_le (A := A) (B := B) (c := c) (t := fun j => (x j).re)
    (y := fun j => (x j).im) (t' := fun j => (x' j).re) (y' := fun j => (x' j).im) hR
    (inv_pos.2 hR0).le (inv_le_one_of_one_le₀ hR) fun j =>
      ⟨(abs_re_le_norm _).trans (h' j).1, (abs_im_le_norm _).trans (h' j).1,
        by simpa using (abs_re_le_norm (x' j - x j)).trans (h' j).2,
        by simpa using (abs_im_le_norm (x' j - x j)).trans (h' j).2⟩
  rw [mul_inv_cancel₀ hR0.ne', mul_one] at h3
  refine h2.trans ((Real.exp_le_exp.2 ?_).trans ((Real.exp_add _ _).trans_le
    (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)))
  have := (abs_le.1 h3).2
  simp only [K]
  linarith

/-- A point of a product of lines whose ends may be turned up. -/
def contourPoint (e d t : ι → ℝ) (j : ι) : ℂ :=
  t j + (e j + d j * |t j|) * I

/-- A weight that grows in all directions. -/
def lineWeight (t : ι → ℝ) : ℝ :=
  ∏ j, (1 + |t j|)

/-- The weight is at least `1`. -/
theorem one_le_lineWeight (t : ι → ℝ) : 1 ≤ lineWeight t :=
  Finset.one_le_prod fun j _ => by linarith [abs_nonneg (t j)]

/-- The weight grows at least as fast as the norm. -/
theorem one_add_norm_le_lineWeight (t : ι → ℝ) : 1 + ‖t‖ ≤ lineWeight t := by
  classical
  rw [← le_sub_iff_add_le', pi_norm_le_iff_of_nonneg (sub_nonneg.2 (one_le_lineWeight t))]
  intro j
  rw [le_sub_iff_add_le', lineWeight, ← Finset.mul_prod_erase univ _ (mem_univ j)]
  exact le_mul_of_one_le_right (by positivity)
    (Finset.one_le_prod fun k _ => by linarith [abs_nonneg (t k)])

omit [Fintype ι] in
/-- The distance of two points of a contour. -/
theorem norm_contourPoint_sub_le (e d t t' : ι → ℝ) (j : ι) :
    ‖contourPoint e d t j - contourPoint e d t' j‖ ≤ (1 + |d j|) * |t j - t' j| := by
  have h : contourPoint e d t j - contourPoint e d t' j =
      (t j - t' j : ℝ) + (d j * (|t j| - |t' j|) : ℝ) * I := by
    simp only [contourPoint]
    push_cast
    ring
  rw [h, add_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add (by rw [norm_real, Real.norm_eq_abs]) ?_)
  rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg _)

omit [Fintype ι] in
/-- The size of a point of a contour. -/
theorem norm_contourPoint_le (e d t : ι → ℝ) (j : ι) :
    ‖contourPoint e d t j‖ ≤ (1 + |e j| + |d j|) * (1 + |t j|) := by
  have h : contourPoint e d t j = (t j : ℝ) + (e j + d j * |t j| : ℝ) * I := by
    simp [contourPoint]
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := abs_add_le (e j) (d j * |t j|)
  rw [abs_mul, abs_abs] at h1
  nlinarith [abs_nonneg (e j), abs_nonneg (d j), abs_nonneg (t j),
    mul_nonneg (abs_nonneg (e j)) (abs_nonneg (t j))]

/-- On a contour on which it is integrable the integrand grows at most polynomially. -/
theorem exists_norm_le_lineWeight_pow (h : GrowsAsDilog φ S C) {e d : ι → ℝ}
    (hS : ∀ t j, contourPoint e d t j ∈ S)
    (hi : Integrable fun t => dilogIntegrand φ A B c (contourPoint e d t)) :
    ∃ M : ℝ, ∀ t, ‖dilogIntegrand φ A B c (contourPoint e d t)‖ ≤
      M * lineWeight t ^ Fintype.card ι := by
  obtain ⟨M, hM, h1⟩ := exists_norm_dilogIntegrand_le h A B c
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℝ, 1 ≤ N ∧ ∀ j, 1 + |e j| + |d j| ≤ N :=
    ⟨1 + ∑ j, (|e j| + |d j|), le_add_of_nonneg_right (by positivity), fun j => by
      have := single_le_sum (f := fun j => |e j| + |d j|) (fun j _ => by positivity) (mem_univ j)
      linarith⟩
  set g : (ι → ℝ) → ℝ := fun t => ‖dilogIntegrand φ A B c (contourPoint e d t)‖ with hg
  refine ⟨M * (∫ t, g t) * (N ^ 2) ^ Fintype.card ι, fun t => ?_⟩
  have hN0 : 0 < N := by linarith
  set R := N * (2 + ‖t‖) with hR
  have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le hN1 (by linarith [norm_nonneg t])
  have hR0 : 0 < R := by linarith
  set r := (N * R)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hN1 hR1)
  have h2 (t' : ι → ℝ) (ht' : t' ∈ Metric.closedBall t r) : g t ≤ M * g t' := by
    have h3 : ‖t' - t‖ ≤ r := by simpa [dist_eq_norm] using ht'
    refine h1 _ _ R hR1 (fun j => ⟨hS t' j, hS t j⟩) fun j => ⟨?_, ?_⟩
    · have h4 : ‖t'‖ ≤ ‖t‖ + 1 := by
        have := norm_le_norm_add_norm_sub' t' t
        linarith
      refine (norm_contourPoint_le e d t' j).trans (mul_le_mul (hN j) ?_ (by positivity) hN0.le)
      have := norm_le_pi_norm t' j
      rw [Real.norm_eq_abs] at this
      linarith
    · refine (norm_contourPoint_sub_le e d t t' j).trans ?_
      have h4 : |t j - t' j| ≤ r := by
        have := norm_le_pi_norm (t' - t) j
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at this
        exact this.trans h3
      have h5 : N * r = R⁻¹ := by
        rw [hr, mul_inv, mul_inv_cancel_left₀ hN0.ne']
      rw [← h5]
      have := hN j
      exact mul_le_mul (by linarith [abs_nonneg (e j)]) h4 (abs_nonneg _) hN0.le
  have h3 : (2 * r) ^ Fintype.card ι * g t ≤ M * ∫ t, g t := by
    have h4 : ∫ _ in Metric.closedBall t r, g t ≤ ∫ t' in Metric.closedBall t r, M * g t' :=
      setIntegral_mono_on (integrableOn_const (by
        rw [Real.volume_pi_closedBall t hr0.le]
        exact ENNReal.ofReal_ne_top)) (hi.norm.const_mul M).integrableOn
        Metric.isClosed_closedBall.measurableSet h2
    rw [setIntegral_const, measureReal_def, Real.volume_pi_closedBall t hr0.le,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, integral_const_mul] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hi.norm (.of_forall fun _ => norm_nonneg _)) hM.le)
  have h4 : 2 * r * (N ^ 2 * (1 + ‖t‖)) ≥ 1 := by
    have h5 : r * (N * R) = 1 := inv_mul_cancel₀ (by positivity)
    have h6 : 2 * (1 + ‖t‖) ≥ 2 + ‖t‖ := by linarith [norm_nonneg t]
    calc 2 * r * (N ^ 2 * (1 + ‖t‖)) = r * N ^ 2 * (2 * (1 + ‖t‖)) := by ring
      _ ≥ r * N ^ 2 * (2 + ‖t‖) := by gcongr
      _ = r * (N * R) := by rw [hR]; ring
      _ = 1 := h5
  have hint : 0 ≤ ∫ t, g t := integral_nonneg fun _ => norm_nonneg _
  calc g t ≤ (2 * r * (N ^ 2 * (1 + ‖t‖))) ^ Fintype.card ι * g t :=
        le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h4)
    _ = (2 * r) ^ Fintype.card ι * g t * (N ^ 2 * (1 + ‖t‖)) ^ Fintype.card ι := by
        rw [mul_pow]
        ring
    _ ≤ M * (∫ t, g t) * (N ^ 2 * lineWeight t) ^ Fintype.card ι := by
        gcongr
        exact one_add_norm_le_lineWeight t
    _ = _ := by
        rw [mul_pow]
        ring

/-- Between two contours on which the integrand is integrable it grows at most polynomially. -/
theorem exists_norm_le_lineWeight_pow_of_mem_Icc (h : GrowsAsDilog φ S C) {e₀ d₀ e₁ d₁ : ι → ℝ}
    (hS : ∀ κ ∈ Set.Icc (0 : ℝ) 1, ∀ t j,
      contourPoint (e₀ + κ • (e₁ - e₀)) (d₀ + κ • (d₁ - d₀)) t j ∈ S)
    (h₀ : Integrable fun t => dilogIntegrand φ A B c (contourPoint e₀ d₀ t))
    (h₁ : Integrable fun t => dilogIntegrand φ A B c (contourPoint e₁ d₁ t)) :
    ∃ M : ℝ, ∀ κ ∈ Set.Icc (0 : ℝ) 1, ∀ t,
      ‖dilogIntegrand φ A B c (contourPoint (e₀ + κ • (e₁ - e₀)) (d₀ + κ • (d₁ - d₀)) t)‖ ≤
        M * lineWeight t ^ Fintype.card ι := by
  have hS₀ (t : ι → ℝ) (j : ι) : contourPoint e₀ d₀ t j ∈ S := by
    simpa using hS 0 ⟨le_rfl, zero_le_one⟩ t j
  have hS₁ (t : ι → ℝ) (j : ι) : contourPoint e₁ d₁ t j ∈ S := by
    simpa using hS 1 ⟨zero_le_one, le_rfl⟩ t j
  obtain ⟨M₀, hM₀⟩ := exists_norm_le_lineWeight_pow h hS₀ h₀
  obtain ⟨M₁, hM₁⟩ := exists_norm_le_lineWeight_pow h hS₁ h₁
  set K := ∑ j, B j * C with hK
  refine ⟨Real.exp (2 * K) * (M₀ + M₁), fun κ hκ t => ?_⟩
  have hre (e d : ι → ℝ) : (fun j => (contourPoint e d t j).re) = t := by
    ext j
    simp [contourPoint]
  have him (e d : ι → ℝ) : (fun j => (contourPoint e d t j).im) = fun j => e j + d j * |t j| := by
    ext j
    simp [contourPoint]
  have h2 := (norm_dilogIntegrand_bounds (A := A) (B := B) (c := c) h (hS κ hκ t)).2
  have h3 := (norm_dilogIntegrand_bounds (A := A) (B := B) (c := c) h (hS₀ t)).1
  have h4 := (norm_dilogIntegrand_bounds (A := A) (B := B) (c := c) h (hS₁ t)).1
  rw [hre, him, ← hK] at h2 h3 h4
  have h5 : (fun j => (e₀ + κ • (e₁ - e₀)) j + (d₀ + κ • (d₁ - d₀)) j * |t j|) =
      (fun j => e₀ j + d₀ j * |t j|) +
        κ • ((fun j => e₁ j + d₁ j * |t j|) - fun j => e₀ j + d₀ j * |t j|) := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [h5, growthExponent_add_smul] at h2
  set E₀ := growthExponent A B c t fun j => e₀ j + d₀ j * |t j|
  set E₁ := growthExponent A B c t fun j => e₁ j + d₁ j * |t j|
  have h6 : Real.exp ((1 - κ) * E₀ + κ * E₁ + K) ≤
      Real.exp (2 * K) * (Real.exp (E₀ - K) + Real.exp (E₁ - K)) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    have h7 : (1 - κ) * E₀ + κ * E₁ ≤ max E₀ E₁ := by
      have := mul_le_mul_of_nonneg_left (le_max_left E₀ E₁) (sub_nonneg.2 hκ.2)
      have := mul_le_mul_of_nonneg_left (le_max_right E₀ E₁) hκ.1
      linarith
    rcases max_choice E₀ E₁ with h8 | h8 <;> rw [h8] at h7
    · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  refine h2.trans (h6.trans ?_)
  rw [mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (h3.trans (hM₀ t)) (h4.trans (hM₁ t)))
    (Real.exp_pos _).le

end Supplements.StateIntegral
