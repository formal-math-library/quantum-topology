import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Heat kernels on the complex line

The Gaussian of variance parameter `r`, the product formula behind its semigroup law, and the
`L¹` moduli of continuity in the space variable and in `r`.
-/

noncomputable section

open MeasureTheory Complex
open scoped ComplexConjugate Real

namespace Hyperbolic.FrameFlow

/-- The heat kernel `exp (-‖z‖²/r) / (π r)` on `ℂ`. -/
def gauss (r : ℝ) (z : ℂ) : ℝ :=
  Real.exp (-(‖z‖ ^ 2 / r)) / (π * r)

lemma gauss_nonneg {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : 0 ≤ gauss r z := by
  unfold gauss; positivity

@[fun_prop]
lemma continuous_gauss (r : ℝ) : Continuous (gauss r) := by
  unfold gauss; fun_prop

lemma gauss_neg (r : ℝ) (z : ℂ) : gauss r (-z) = gauss r z := by
  simp [gauss]

/-- The heat kernel is invariant under rotations. -/
lemma gauss_mul_of_norm_eq_one (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    gauss r (u * z) = gauss r z := by
  simp [gauss, hu]

/-- Scaling of the space variable is scaling of the parameter. -/
lemma gauss_real_mul (r : ℝ) {c : ℝ} (hc : c ≠ 0) (z : ℂ) :
    gauss r ((c : ℂ) * z) = gauss (r / c ^ 2) z / c ^ 2 := by
  simp only [gauss, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [div_div_eq_mul_div, mul_comm (c ^ 2), div_div]
  congr 1
  field_simp

lemma integrable_gauss {r : ℝ} (hr : 0 < r) : Integrable (gauss r) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := ((r⁻¹ : ℝ) : ℂ))
    (by simpa using inv_pos.2 hr) 0 (0 : ℂ)).norm
  refine (h.div_const (π * r)).congr (.of_forall fun z => ?_)
  simp [gauss, norm_exp, div_eq_inv_mul, ← ofReal_pow]
  exact Or.inl (Or.inl (by field_simp))

/-- The heat kernel has mass one. -/
lemma integral_gauss {r : ℝ} (hr : 0 < r) : ∫ z, gauss r z = 1 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) (inv_pos.2 hr)
  simp only [Complex.finrank_real_complex, Nat.cast_ofNat, div_self (two_ne_zero' ℝ),
    Real.rpow_one, div_inv_eq_mul] at h
  simp only [gauss, integral_div]
  rw [show (fun z : ℂ => Real.exp (-(‖z‖ ^ 2 / r))) =
      fun z => Real.exp (-r⁻¹ * ‖z‖ ^ 2) by funext z; ring_nf, h, div_self]
  positivity

/-- The second moment density is dominated by the heat kernel of twice the parameter. -/
lemma sq_mul_gauss_le {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖z‖ ^ 2 / r * gauss r z ≤ 4 * gauss (2 * r) z := by
  have key : ∀ x : ℝ, x * Real.exp (-x) ≤ 2 * Real.exp (-(x / 2)) := fun x => by
    have h : -(x / 2) + 1 ≤ Real.exp (-(x / 2)) := Real.add_one_le_exp _
    have h' : x / 2 + 1 ≤ Real.exp (x / 2) := Real.add_one_le_exp _
    have : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [Real.exp_pos (-x)]
  calc ‖z‖ ^ 2 / r * gauss r z
      = ‖z‖ ^ 2 / r * Real.exp (-(‖z‖ ^ 2 / r)) / (π * r) := by simp [gauss, mul_div_assoc]
    _ ≤ 2 * Real.exp (-(‖z‖ ^ 2 / r / 2)) / (π * r) := by gcongr ?_ / _; exact key _
    _ = 4 * gauss (2 * r) z := by
      simp only [gauss, div_div, mul_comm r 2]; ring

/-- The first moment density is dominated by two heat kernels. -/
lemma norm_mul_gauss_le {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖z‖ * gauss r z ≤ √r * (gauss r z + 2 * gauss (2 * r) z) := by
  have hs : 0 < √r := Real.sqrt_pos.2 hr
  have h : ‖z‖ ≤ √r * (1 / 2 + ‖z‖ ^ 2 / r / 2) := by
    rw [← mul_le_mul_iff_of_pos_left hs]
    calc √r * ‖z‖ ≤ (√r * √r + ‖z‖ ^ 2) / 2 := by nlinarith [sq_nonneg (√r - ‖z‖)]
      _ = √r * √r * (1 / 2 + ‖z‖ ^ 2 / r / 2) := by
        rw [Real.mul_self_sqrt hr.le]; field_simp
      _ = _ := by ring
  calc ‖z‖ * gauss r z ≤ √r * (1 / 2 + ‖z‖ ^ 2 / r / 2) * gauss r z :=
        mul_le_mul_of_nonneg_right h (gauss_nonneg hr.le z)
    _ ≤ √r * (gauss r z + 2 * gauss (2 * r) z) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hs.le
        nlinarith [sq_mul_gauss_le hr z, gauss_nonneg hr.le z]

lemma integrable_norm_mul_gauss {r : ℝ} (hr : 0 < r) :
    Integrable fun z : ℂ => ‖z‖ * gauss r z :=
  Integrable.mono' (((integrable_gauss hr).add
    ((integrable_gauss (by positivity : 0 < 2 * r)).const_mul 2)).const_mul √r)
    (by fun_prop) (.of_forall fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg z) (gauss_nonneg hr.le z))]
      exact norm_mul_gauss_le hr z)

lemma integrable_sq_mul_gauss {r : ℝ} (hr : 0 < r) :
    Integrable fun z : ℂ => ‖z‖ ^ 2 * gauss r z :=
  Integrable.mono' (((integrable_gauss (by positivity : 0 < 2 * r)).const_mul (4 * r)))
    (by fun_prop) (.of_forall fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gauss_nonneg hr.le z))]
      have h := mul_le_mul_of_nonneg_left (sq_mul_gauss_le hr z) hr.le
      field_simp at h ⊢
      linarith)

/-- The first moment is at most `3 √r`. -/
lemma integral_norm_mul_gauss_le {r : ℝ} (hr : 0 < r) :
    ∫ z : ℂ, ‖z‖ * gauss r z ≤ 3 * √r := by
  have h2 : (0 : ℝ) < 2 * r := by positivity
  have hi : Integrable fun z => √r * (gauss r z + 2 * gauss (2 * r) z) :=
    ((integrable_gauss hr).add ((integrable_gauss h2).const_mul 2)).const_mul √r
  refine (integral_mono (integrable_norm_mul_gauss hr) hi (norm_mul_gauss_le hr)).trans_eq ?_
  rw [integral_const_mul, integral_add (integrable_gauss hr) ((integrable_gauss h2).const_mul 2),
    integral_const_mul, integral_gauss hr, integral_gauss h2]
  ring

/-- Completing the square: the product of two heat kernels. -/
lemma gauss_mul_gauss {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (u z : ℂ) :
    gauss σ u * gauss τ (z - u) =
      gauss (σ + τ) z * gauss (σ * τ / (σ + τ)) (u - ((σ / (σ + τ) : ℝ) : ℂ) * z) := by
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := fun w => by
    rw [← normSq_eq_norm_sq, normSq_apply]
  have hst : (0 : ℝ) < σ + τ := by positivity
  simp only [gauss, hn, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
    add_zero]
  rw [div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add]
  congr 1
  · congr 1; field_simp; ring
  · field_simp

/-- Multiplication by `i` preserves Lebesgue measure. -/
lemma measurePreserving_I_mul : MeasurePreserving (fun u : ℂ => I * u) volume volume := by
  set a : Circle := ⟨I, by simp [Submonoid.unitSphere]⟩ with ha
  have h : MeasurePreserving (_root_.rotation a : ℂ → ℂ) volume volume :=
    (_root_.rotation a).measurePreserving
  have hf : (_root_.rotation a : ℂ → ℂ) = fun u => I * u := funext fun u => rotation_apply a u
  rwa [hf] at h

/-- The moments `∫ uⁿ` of the heat kernel vanish for `n = 1, 2`. -/
lemma integral_pow_mul_gauss {r : ℝ} {n : ℕ} (hn : n = 1 ∨ n = 2) :
    ∫ u : ℂ, u ^ n * gauss r u = 0 := by
  rcases hn with rfl | rfl
  · have h := integral_neg_eq_self (fun u : ℂ => u ^ 1 * gauss r u) (volume : Measure ℂ)
    simp only [gauss_neg, pow_one, neg_mul, integral_neg] at h ⊢
    exact CharZero.neg_eq_self_iff.1 h
  · have h := measurePreserving_I_mul.integral_comp
      (MeasurableEquiv.mulLeft₀ I I_ne_zero).measurableEmbedding
      (fun u : ℂ => u ^ 2 * gauss r u)
    simp only [gauss_mul_of_norm_eq_one r norm_I, mul_pow, I_sq, neg_mul, one_mul,
      integral_neg] at h
    exact CharZero.neg_eq_self_iff.1 h

lemma integrable_pow_mul_gauss {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : n ≤ 2) :
    Integrable fun u : ℂ => u ^ n * gauss r u := by
  interval_cases n
  · simpa using (integrable_gauss hr).ofReal (𝕜 := ℂ)
  · refine (integrable_norm_mul_gauss hr).mono' (by fun_prop) (.of_forall fun z => ?_)
    simp [abs_of_nonneg (gauss_nonneg hr.le z)]
  · refine (integrable_sq_mul_gauss hr).mono' (by fun_prop) (.of_forall fun z => ?_)
    simp [abs_of_nonneg (gauss_nonneg hr.le z)]

/-- Convolution of a heat kernel times `uⁿ` (`n ≤ 2`) with a heat kernel. -/
lemma integral_pow_mul_gauss_mul_gauss {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {n : ℕ} (hn : n ≤ 2)
    (z : ℂ) :
    ∫ u : ℂ, u ^ n * gauss σ u * gauss τ (z - u) =
      (((σ / (σ + τ) : ℝ) : ℂ) * z) ^ n * gauss (σ + τ) z := by
  set c : ℂ := ((σ / (σ + τ) : ℝ) : ℂ) * z with hc
  have hκ : 0 < σ * τ / (σ + τ) := by positivity
  set κ := σ * τ / (σ + τ)
  have hpt : ∀ u : ℂ, u ^ n * gauss σ u * gauss τ (z - u) =
      (fun w : ℂ => (w + c) ^ n * gauss κ w) (u - c) * (gauss (σ + τ) z : ℂ) := fun u => by
    simp only [mul_assoc, ← ofReal_mul, gauss_mul_gauss hσ hτ u z, sub_add_cancel, hc, κ]
    push_cast
    ring
  rw [integral_congr_ae (.of_forall hpt), integral_mul_const,
    integral_sub_right_eq_self (fun w : ℂ => (w + c) ^ n * gauss κ w) c]
  congr 1
  interval_cases n
  · simp only [pow_zero, one_mul]
    exact integral_ofReal.trans ((congrArg _ (integral_gauss hκ)).trans ofReal_one)
  · have h0 := integral_pow_mul_gauss (r := κ) (n := 1) (.inl rfl)
    have i1 := integrable_pow_mul_gauss hκ (n := 1) (by norm_num)
    simp only [pow_one, add_mul] at h0 i1 ⊢
    have i0 : Integrable fun w : ℂ => c * (gauss κ w : ℂ) :=
      (integrable_gauss hκ).ofReal.const_mul c
    have e0 : ∫ w : ℂ, (gauss κ w : ℂ) = 1 :=
      integral_ofReal.trans ((congrArg _ (integral_gauss hκ)).trans ofReal_one)
    rw [integral_add i1 i0, h0, integral_const_mul, e0]
    simp
  · have h1 := integral_pow_mul_gauss (r := κ) (n := 1) (.inl rfl)
    have h2 := integral_pow_mul_gauss (r := κ) (n := 2) (.inr rfl)
    have i1 := integrable_pow_mul_gauss hκ (n := 1) (by norm_num)
    have i2 := integrable_pow_mul_gauss hκ (n := 2) le_rfl
    simp only [pow_one] at h1 i1
    have hexp : ∀ w : ℂ, (w + c) ^ 2 * gauss κ w =
        w ^ 2 * gauss κ w + (2 * c) * (w * gauss κ w) + c ^ 2 * gauss κ w := fun w => by ring
    have i0 : Integrable fun w : ℂ => c ^ 2 * (gauss κ w : ℂ) :=
      (integrable_gauss hκ).ofReal.const_mul (c ^ 2)
    have ii : Integrable fun w : ℂ => 2 * c * (w * gauss κ w) := i1.const_mul (2 * c)
    have i3 : Integrable fun w : ℂ => w ^ 2 * gauss κ w + 2 * c * (w * gauss κ w) := i2.add ii
    have e0 : ∫ w : ℂ, (gauss κ w : ℂ) = 1 :=
      integral_ofReal.trans ((congrArg _ (integral_gauss hκ)).trans ofReal_one)
    rw [integral_congr_ae (.of_forall hexp), integral_add i3 i0, integral_add i2 ii, h2,
      integral_const_mul, h1, integral_const_mul, e0]
    simp

/-- Real form of `integral_pow_mul_gauss_mul_gauss`. -/
lemma integral_re_pow_mul_gauss_mul_gauss {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {n : ℕ} (hn : n ≤ 2)
    (a z : ℂ) :
    ∫ u : ℂ, (a * u ^ n).re * gauss σ u * gauss τ (z - u) =
      (σ / (σ + τ)) ^ n * ((a * z ^ n).re * gauss (σ + τ) z) := by
  have hint : Integrable fun u : ℂ => a * (u ^ n * gauss σ u * gauss τ (z - u)) := by
    refine Integrable.const_mul ((integrable_pow_mul_gauss hσ hn).mul_bdd
      (c := 1 / (π * τ)) (by fun_prop) (.of_forall fun u => ?_)) a
    rw [norm_real, Real.norm_of_nonneg (gauss_nonneg hτ.le _), gauss]
    gcongr
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h := congrArg (fun w => (a * w).re) (integral_pow_mul_gauss_mul_gauss hσ hτ hn z)
  simp only [← integral_const_mul] at h
  have hpt : (fun u : ℂ => (a * (u ^ n * gauss σ u * gauss τ (z - u))).re) =
      fun u => (a * u ^ n).re * gauss σ u * gauss τ (z - u) := by
    funext u; simp [mul_re, mul_im]; ring
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at h
  simp only [Complex.reCLM_apply, hpt] at h
  rw [h, mul_pow, ← ofReal_pow]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im]
  ring

lemma abs_exp_neg_sub_exp_neg_le (x y : ℝ) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| * (Real.exp (-x) + Real.exp (-y)) := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x, add_comm (Real.exp _)]; exact this y x (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 h)]
  have h1 : x - y + 1 ≤ Real.exp (x - y) := Real.add_one_le_exp _
  have h2 : Real.exp (-y) = Real.exp (-x) * Real.exp (x - y) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (-x), Real.exp_pos (-y), mul_nonneg (sub_nonneg.2 h) (Real.exp_pos (-y)).le]

/-- `L¹` modulus of continuity of translations of the heat kernel. -/
lemma integral_abs_gauss_sub_translate_le {r : ℝ} (hr : 0 < r) (s : ℂ) :
    ∫ z : ℂ, |gauss r (z - s) - gauss r z| ≤ ‖s‖ / r * (12 * √r + 4 * ‖s‖) := by
  have hpt : ∀ z : ℂ, |gauss r (z - s) - gauss r z| ≤
      ‖s‖ / r * ((2 * ‖z‖ * gauss r z + ‖s‖ * gauss r z) +
        (2 * (‖z - s‖ * gauss r (z - s)) + 3 * ‖s‖ * gauss r (z - s))) := fun z => by
    have hxy : |‖z - s‖ ^ 2 / r - ‖z‖ ^ 2 / r| ≤ ‖s‖ / r * (2 * ‖z‖ + ‖s‖) := by
      rw [← sub_div, abs_div, abs_of_pos hr, div_mul_eq_mul_div]
      gcongr
      rw [sq_sub_sq, abs_mul, mul_comm]
      gcongr
      · simpa using abs_norm_sub_norm_le (z - s) z
      · rw [abs_of_nonneg (by positivity)]
        linarith [norm_sub_le z s]
    have h2 : ‖z‖ ≤ ‖z - s‖ + ‖s‖ := norm_le_norm_sub_add z s
    have hp : 0 < π * r := by positivity
    calc |gauss r (z - s) - gauss r z|
        = |Real.exp (-(‖z - s‖ ^ 2 / r)) - Real.exp (-(‖z‖ ^ 2 / r))| / (π * r) := by
          rw [gauss, gauss, ← sub_div, abs_div, abs_of_pos hp]
      _ ≤ ‖s‖ / r * (2 * ‖z‖ + ‖s‖) *
            (Real.exp (-(‖z - s‖ ^ 2 / r)) + Real.exp (-(‖z‖ ^ 2 / r))) / (π * r) := by
          gcongr
          exact (abs_exp_neg_sub_exp_neg_le _ _).trans
            (mul_le_mul_of_nonneg_right hxy (by positivity))
      _ = ‖s‖ / r * ((2 * ‖z‖ * gauss r z + ‖s‖ * gauss r z) +
            (2 * ‖z‖ + ‖s‖) * gauss r (z - s)) := by simp only [gauss]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
          nlinarith [gauss_nonneg hr.le (z - s)]
  have i0 := integrable_gauss hr
  have i1 := integrable_norm_mul_gauss hr
  have i0' := i0.comp_sub_right s
  have i1' := i1.comp_sub_right s
  have iA : Integrable fun z => 2 * ‖z‖ * gauss r z + ‖s‖ * gauss r z := by
    simpa only [mul_assoc] using! (i1.const_mul 2).add (i0.const_mul ‖s‖)
  have iB : Integrable fun z =>
      2 * (‖z - s‖ * gauss r (z - s)) + 3 * ‖s‖ * gauss r (z - s) :=
    (i1'.const_mul 2).add (i0'.const_mul _)
  refine (integral_mono ((i0'.sub i0).abs) ((iA.add iB).const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [integral_add' iA iB]
  simp only [mul_assoc] at iA ⊢
  rw [integral_add (i1.const_mul 2) (i0.const_mul ‖s‖),
    integral_add (i1'.const_mul 2) (by simpa only [mul_assoc] using i0'.const_mul (3 * ‖s‖))]
  simp only [integral_const_mul, integral_gauss hr,
    integral_sub_right_eq_self (fun z : ℂ => ‖z‖ * gauss r z) s,
    integral_sub_right_eq_self (gauss r) s]
  linarith [integral_norm_mul_gauss_le hr]

/-- `L¹` modulus of continuity of the heat kernel in its parameter. -/
lemma integral_abs_gauss_sub_param_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∫ z : ℂ, |gauss c z - gauss r z| ≤ |c⁻¹ - r⁻¹| * (c + 4 * c ^ 2 / r + 4 * r) := by
  have hpt : ∀ z : ℂ, |gauss c z - gauss r z| ≤
      |c⁻¹ - r⁻¹| * (c * gauss c z + (4 * c ^ 2 / r * gauss (2 * c) z + 4 * r * gauss (2 * r) z)) :=
    fun z => by
    set x := ‖z‖ ^ 2 with hx
    set A := Real.exp (-(x / c))
    set B := Real.exp (-(x / r))
    have hx0 : 0 ≤ x := by positivity
    have hAB : |A - B| ≤ |c⁻¹ - r⁻¹| * (x * A + x * B) := by
      refine (abs_exp_neg_sub_exp_neg_le _ _).trans_eq ?_
      rw [show x / c - x / r = (c⁻¹ - r⁻¹) * x by ring, abs_mul, abs_of_nonneg hx0]; ring
    have hA := mul_le_mul_of_nonneg_left (sq_mul_gauss_le hc z) (sq_nonneg c)
    have hB := mul_le_mul_of_nonneg_left (sq_mul_gauss_le hr z) (sq_nonneg r)
    calc |gauss c z - gauss r z| = |(c⁻¹ - r⁻¹) * A + r⁻¹ * (A - B)| / π := by
          rw [← abs_of_pos Real.pi_pos, ← abs_div]
          simp only [gauss, A, B, x]
          congr 1; field_simp; ring
      _ ≤ (|c⁻¹ - r⁻¹| * A + r⁻¹ * (|c⁻¹ - r⁻¹| * (x * A + x * B))) / π := by
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _ : 0 < A),
            abs_of_pos (inv_pos.2 hr)]
          gcongr
      _ = |c⁻¹ - r⁻¹| * (c * gauss c z +
            (c ^ 2 * (x / c * gauss c z) / r + r ^ 2 * (x / r * gauss r z) / r)) := by
          simp only [gauss, A, B, x]; field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add ?_ ?_) _) (abs_nonneg _)
          · refine (div_le_div_of_nonneg_right hA hr.le).trans_eq ?_
            ring
          · refine (div_le_div_of_nonneg_right hB hr.le).trans_eq ?_
            field_simp
  have i1 := (integrable_gauss hc).const_mul c
  have i2 := (integrable_gauss (by positivity : 0 < 2 * c)).const_mul (4 * c ^ 2 / r)
  have i3 := (integrable_gauss (by positivity : 0 < 2 * r)).const_mul (4 * r)
  refine (integral_mono ((integrable_gauss hc).sub (integrable_gauss hr)).abs
    ((i1.add (i2.add i3)).const_mul _) hpt).trans_eq ?_
  rw [integral_const_mul, integral_add' i1 (i2.add i3), integral_add' i2 i3, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_gauss hc,
    integral_gauss (by positivity : 0 < 2 * c), integral_gauss (by positivity : 0 < 2 * r)]
  ring

end Hyperbolic.FrameFlow
