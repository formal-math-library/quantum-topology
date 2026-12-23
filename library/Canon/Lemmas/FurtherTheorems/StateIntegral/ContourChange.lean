/-
The change of the contour of a state integral.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.ContourGrowth
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Data.Real.Sign
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The change of the contour of a state integral

The integrand of a state integral grows at most polynomially between two contours over which it is
integrable.  A regulator makes it decay there, so the integrals of the regularised integrand over
the two contours agree, and so do their limits.

## Main results

* `Supplements.StateIntegral.integral_contourPoint_eq`: the integrals over two contours agree, for
  any function with the growth of a quantum dilogarithm.
-/

noncomputable section

open Complex Finset MeasureTheory

open scoped Matrix Real

namespace Supplements.StateIntegral

variable {ι : Type*} [Fintype ι] {φ : ℂ → ℂ} {S : Set ℂ} {C : ℝ}

omit [Fintype ι] in
/-- The bent lines are the contours in another parameter. -/
theorem contourPoint_mul_abs (e d u : ι → ℝ) :
    contourPoint e d (fun j => u j * |u j|) = bentPoint e d u := by
  ext j
  simp [contourPoint, bentPoint, abs_mul, sq]

/-- The weights of a point in the two parameters agree. -/
theorem lineWeight_mul_abs (u : ι → ℝ) : lineWeight (fun j => u j * |u j|) = bentWeight u := by
  simp [lineWeight, bentWeight, abs_mul, sq]

/-- The signed square is strictly monotone. -/
theorem strictMono_mul_abs : StrictMono fun x : ℝ => x * |x| := fun x y h => by
  simp only
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hx, hy] <;>
      nlinarith [pow_pos (sub_pos.2 h) 2, sq_nonneg (x + y)]

/-- The signed square is surjective. -/
theorem surjective_mul_abs : Function.Surjective fun x : ℝ => x * |x| := fun x => by
  rcases le_total 0 x with hx | hx
  · exact ⟨√x, by simp only [abs_of_nonneg (Real.sqrt_nonneg x), Real.mul_self_sqrt hx]⟩
  · refine ⟨-√(-x), ?_⟩
    simp only [abs_neg, abs_of_nonneg (Real.sqrt_nonneg (-x)), neg_mul,
      Real.mul_self_sqrt (neg_nonneg.2 hx), neg_neg]

/-- The substitution `t = u |u|` in each variable. -/
theorem integral_mul_abs (f : (ι → ℝ) → ℂ) :
    ∫ t, f t = ∫ u : ι → ℝ, (∏ j, (2 * |u j|)) • f fun j => u j * |u j| := by
  have h1 (u : ι → ℝ) : HasFDerivAt (fun (u : ι → ℝ) j => u j * |u j|)
      (ContinuousLinearMap.pi fun j =>
        (ContinuousLinearMap.toSpanSingleton ℝ (2 * |u j|)).comp (ContinuousLinearMap.proj j)) u :=
    hasFDerivAt_pi.2 fun j => HasFDerivAt.comp (f := fun u : ι → ℝ => u j) u
      (hasDerivAt_mul_abs (u j)).hasFDerivAt (hasFDerivAt_apply j u)
  have h2 : Function.Surjective fun (u : ι → ℝ) j => u j * |u j| := fun t => by
    choose u hu using surjective_mul_abs
    exact ⟨fun j => u (t j), funext fun j => hu (t j)⟩
  have h3 : Function.Injective fun (u : ι → ℝ) j => u j * |u j| := fun u v h =>
    funext fun j => strictMono_mul_abs.injective (congrFun h j)
  have h4 := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun u _ => (h1 u).hasFDerivWithinAt) h3.injOn f
  rw [Set.image_univ, h2.range_eq, setIntegral_univ, setIntegral_univ] at h4
  rw [h4]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [ContinuousLinearMap.det_pi, ContinuousLinearMap.det_toSpanSingleton]
  rw [abs_of_nonneg (by positivity)]

/-- The factors of a contour for the parameters of the two kinds. -/
theorem prod_bentDeriv (d u : ι → ℝ) : ∏ j, bentDeriv d u j =
    (∏ j, (2 * |u j|) : ℝ) * ∏ j, (1 + d j * ((u j * |u j|).sign : ℝ) * I) := by
  push_cast
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have h : |u j| * (u j * |u j|).sign = u j := by
    rcases lt_trichotomy (u j) 0 with h | h | h
    · rw [abs_of_neg h, Real.sign_of_neg (by nlinarith), mul_neg_one, neg_neg]
    · simp [h]
    · rw [abs_of_pos h, Real.sign_of_pos (by nlinarith), mul_one]
  have h' : ((|u j| : ℝ) : ℂ) * ((u j * |u j|).sign : ℝ) = u j := by exact_mod_cast h
  rw [bentDeriv]
  push_cast
  linear_combination (-2 * d j * I) * h'

/-- A factor that makes an integrand decay. -/
def regulator (p : ℕ) (η : ℝ) (x : ι → ℂ) : ℂ :=
  (∏ j, (1 - η * I * x j)⁻¹) ^ p

/-- The size of a factor of the regulator. -/
theorem norm_regulator_factor {η t : ℝ} {z : ℂ} (h0 : 0 < η) (h1 : η ≤ 1) (hz : 0 ≤ z.im)
    (ht : |t| ≤ |z.re| + 1) : 1 ≤ ‖1 - η * I * z‖ ∧ η * (1 + |t|) ≤ 3 * ‖1 - η * I * z‖ := by
  have h2 : 1 ≤ ‖1 - η * I * z‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [sub_re, one_re, mul_assoc, re_ofReal_mul, I_mul_re]
    nlinarith
  have h3 : η * |z.re| ≤ ‖1 - η * I * z‖ := by
    refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
    rw [sub_im, one_im, mul_assoc, im_ofReal_mul, I_mul_im, zero_sub, abs_neg, abs_mul,
      abs_of_pos h0]
  exact ⟨h2, by nlinarith⟩

/-- The regulator is at most `1` above the real lines. -/
theorem norm_regulator_le_one {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) {x : ι → ℂ} (hx : ∀ j, 0 ≤ (x j).im)
    (p : ℕ) : ‖regulator p η x‖ ≤ 1 := by
  rw [regulator, norm_pow, norm_prod]
  refine pow_le_one₀ (by positivity) (prod_le_one (fun j _ => norm_nonneg _) fun j _ => ?_)
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (norm_regulator_factor (t := 0) h0 h1 (hx j) (by
    rw [abs_zero]
    positivity)).1

/-- The decay of the regulator. -/
theorem norm_regulator_le {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) {x : ι → ℂ} {t : ι → ℝ}
    (hx : ∀ j, 0 ≤ (x j).im ∧ |t j| ≤ |(x j).re| + 1) (p : ℕ) :
    ‖regulator p η x‖ ≤ ((3 / η) ^ Fintype.card ι * (lineWeight t)⁻¹) ^ p := by
  rw [regulator, norm_pow, norm_prod, lineWeight, ← prod_inv_distrib, ← card_univ, ← prod_const,
    ← prod_mul_distrib]
  refine pow_le_pow_left₀ (by positivity) (prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ?_) _
  obtain ⟨h2, h3⟩ := norm_regulator_factor h0 h1 (hx j).1 (hx j).2
  have h4 : 0 < 1 + |t j| := by positivity
  rw [norm_inv, inv_le_comm₀ (by linarith) (by positivity), mul_inv, inv_inv, inv_div]
  linarith

/-- A finite product of functions of several variables is differentiable where the factors are. -/
theorem differentiableAt_prod {f : ι → (ι → ℂ) → ℂ} {x : ι → ℂ}
    (h : ∀ j, DifferentiableAt ℂ (f j) x) : DifferentiableAt ℂ (fun x => ∏ j, f j x) x := by
  classical
  exact (HasFDerivAt.finsetProd fun j _ => (h j).hasFDerivAt).differentiableAt

/-- The regulator is holomorphic above the real lines. -/
theorem differentiableAt_regulator {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) {x : ι → ℂ}
    (hx : ∀ j, 0 ≤ (x j).im) (p : ℕ) : DifferentiableAt ℂ (regulator p η) x := by
  have h2 (j : ι) : DifferentiableAt ℂ (fun x : ι → ℂ => (1 - η * I * x j)⁻¹) x := by
    refine DifferentiableAt.fun_inv (by fun_prop) (norm_pos_iff.1 (one_pos.trans_le
      (norm_regulator_factor (t := 0) h0 h1 (hx j) (by
        rw [abs_zero]
        positivity)).1))
  exact (differentiableAt_prod h2).fun_pow p

/-- The regulator tends to `1`. -/
theorem tendsto_regulator (p : ℕ) (x : ι → ℂ) :
    Filter.Tendsto (fun η => regulator p η x) (nhds 0) (nhds 1) := by
  have : ContinuousAt (fun η : ℝ => regulator p η x) 0 := by
    simp only [regulator]
    refine ContinuousAt.pow (tendsto_finsetProd _ fun j _ => ?_) p
    refine ContinuousAt.inv₀ (by fun_prop) (by simp)
  simpa [ContinuousAt, regulator] using this

variable {A : Matrix ι ι ℝ} {B : ι → ℕ} {c : ι → ℂ}

/-- The integrand is holomorphic where the quantum dilogarithms are. -/
theorem differentiableAt_dilogIntegrand {x : ι → ℂ} (h : ∀ j, DifferentiableAt ℂ φ (x j)) :
    DifferentiableAt ℂ (dilogIntegrand φ A B c) x := by
  have h1 (j : ι) : DifferentiableAt ℂ (fun x : ι → ℂ => φ (x j) ^ B j) x :=
    (DifferentiableAt.comp (f := fun x : ι → ℂ => x j) x (h j) (by fun_prop)).fun_pow _
  refine (differentiableAt_prod h1).fun_mul (DifferentiableAt.cexp ?_)
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

section Independence

variable {e₀ d₀ e₁ d₁ : ι → ℝ} {r : ℝ}

/-- The bounds that Stokes' theorem needs. -/
theorem exists_bounds_regulator (h : GrowsAsDilog φ S C) (hS0 : ∀ x ∈ S, 0 ≤ x.im) (hr : 0 < r)
    (hS : ∀ κ ∈ Set.Icc (0 : ℝ) 1, ∀ t j x,
      ‖x - contourPoint (e₀ + κ • (e₁ - e₀)) (d₀ + κ • (d₁ - d₀)) t j‖ ≤ r → x ∈ S)
    (h₀ : Integrable fun t => dilogIntegrand φ A B c (contourPoint e₀ d₀ t))
    (h₁ : Integrable fun t => dilogIntegrand φ A B c (contourPoint e₁ d₁ t))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) : ∃ M : ℝ, ∀ κ ∈ Set.Icc (0 : ℝ) 1, ∀ t,
      let x := contourPoint (e₀ + κ • (e₁ - e₀)) (d₀ + κ • (d₁ - d₀)) t
      let F : (ι → ℂ) → ℂ := fun x => dilogIntegrand φ A B c x * regulator (Fintype.card ι + 5) η x
      DifferentiableAt ℂ F x ∧ ‖F x‖ ≤ M * (lineWeight t)⁻¹ ^ 4 ∧
        ‖fderiv ℂ F x‖ ≤ M * (lineWeight t)⁻¹ ^ 4 := by
  obtain ⟨M₁, hM₁, h1⟩ := exists_norm_dilogIntegrand_le h A B c
  obtain ⟨M₂, h2⟩ := exists_norm_le_lineWeight_pow_of_mem_Icc h
    (fun κ hκ t j => hS κ hκ t j _ (by simpa using hr.le)) h₀ h₁
  obtain ⟨N, hN1, hNr, hN⟩ : ∃ N : ℝ, 1 ≤ N ∧ r⁻¹ ≤ N ∧ ∀ κ ∈ Set.Icc (0 : ℝ) 1, ∀ j,
      1 + |(e₀ + κ • (e₁ - e₀)) j| + |(d₀ + κ • (d₁ - d₀)) j| ≤ N := by
    refine ⟨1 + r⁻¹ + ∑ j, (|e₀ j| + |e₁ j - e₀ j| + (|d₀ j| + |d₁ j - d₀ j|)), ?_, ?_,
      fun κ hκ j => ?_⟩
    · rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    · have : 0 ≤ ∑ j, (|e₀ j| + |e₁ j - e₀ j| + (|d₀ j| + |d₁ j - d₀ j|)) := by positivity
      linarith
    · have h3 := single_le_sum (f := fun j => |e₀ j| + |e₁ j - e₀ j| + (|d₀ j| + |d₁ j - d₀ j|))
        (fun j _ => by positivity) (mem_univ j)
      have h4 (a b : ℝ) : |a + κ * (b - a)| ≤ |a| + |b - a| := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_nonneg hκ.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hκ.2
      have h5 := h4 (e₀ j) (e₁ j)
      have h6 := h4 (d₀ j) (d₁ j)
      have h7 := inv_pos.2 hr
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h3 ⊢
      linarith
  have hN0 : 0 < N := by linarith
  set n := Fintype.card ι with hn
  set M₃ := M₁ * |M₂| * ((3 / η) ^ n) ^ (n + 5) with hM₃
  have hM₃0 : 0 ≤ M₃ := by positivity
  refine ⟨2 * M₃ * N, fun κ hκ t => ?_⟩
  intro x F
  set W := lineWeight t with hW
  have hW1 : 1 ≤ W := one_le_lineWeight t
  have hW0 : 0 < W := by linarith
  set R := N * W with hR
  have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le hN1 hW1
  have hR0 : 0 < R := by linarith
  have hRr : R⁻¹ ≤ r := by
    rw [inv_le_comm₀ hR0 hr]
    exact hNr.trans (le_mul_of_one_le_right hN0.le hW1)
  -- the points nearby
  have h3 (y : ι → ℂ) (hy : ‖y - x‖ ≤ R⁻¹) :
      (∀ j, y j ∈ S) ∧ DifferentiableAt ℂ F y ∧ ‖F y‖ ≤ M₃ * W⁻¹ ^ 5 := by
    have h4 (j : ι) : ‖y j - x j‖ ≤ R⁻¹ := (norm_le_pi_norm (y - x) j).trans hy
    have h5 (j : ι) : y j ∈ S := hS κ hκ t j _ ((h4 j).trans hRr)
    have h6 (j : ι) : 0 ≤ (y j).im := hS0 _ (h5 j)
    refine ⟨h5, (differentiableAt_dilogIntegrand fun j => (h _ (h5 j)).1).fun_mul
      (differentiableAt_regulator hη0 hη1 h6 _), ?_⟩
    have h7 : ‖dilogIntegrand φ A B c y‖ ≤ M₁ * (|M₂| * W ^ n) := by
      refine (h1 x y R hR1 (fun j => ⟨hS κ hκ t j _ (by simpa [x] using hr.le), h5 j⟩)
        fun j => ⟨(norm_contourPoint_le _ _ t j).trans (mul_le_mul (hN κ hκ j) ?_ (by positivity)
          hN0.le), h4 j⟩).trans (mul_le_mul_of_nonneg_left ((h2 κ hκ t).trans
            (mul_le_mul_of_nonneg_right (le_abs_self M₂) (by positivity))) hM₁.le)
      have := norm_le_pi_norm t j
      rw [Real.norm_eq_abs] at this
      exact (add_le_add le_rfl this).trans (one_add_norm_le_lineWeight t)
    have h8 (j : ι) : |t j| ≤ |(y j).re| + 1 := by
      have h9 := (abs_re_le_norm (y j - x j)).trans ((h4 j).trans (inv_le_one_of_one_le₀ hR1))
      have h10 : (x j).re = t j := by simp [x, contourPoint]
      rw [sub_re, h10, abs_sub_comm] at h9
      have := abs_sub_abs_le_abs_sub (t j) (y j).re
      linarith
    have h9 := norm_regulator_le hη0 hη1 (fun j => ⟨h6 j, h8 j⟩) (n + 5)
    rw [norm_mul]
    refine (mul_le_mul h7 h9 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [hM₃, ← hW, ← hn, mul_pow, pow_add W⁻¹]
    have h10 : W ^ n * W⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hW0.ne', one_pow]
    linear_combination M₁ * |M₂| * ((3 / η) ^ n) ^ (n + 5) * W⁻¹ ^ 5 * h10
  have h4 := h3 x (by simpa using hR0.le)
  have hW' : 0 ≤ W⁻¹ := (inv_pos.2 hW0).le
  have h5 : M₃ * W⁻¹ ^ 5 ≤ M₃ * W⁻¹ ^ 4 := by
    gcongr ?_ * ?_
    exact pow_le_pow_of_le_one hW' (inv_le_one_of_one_le₀ hW1) (by norm_num)
  refine ⟨h4.2.1, h4.2.2.trans (h5.trans ?_), ?_⟩
  · gcongr
    nlinarith
  · have h6 : ‖fderiv ℂ F x‖ ≤ 2 * (M₃ * W⁻¹ ^ 5) / R⁻¹ := by
      refine norm_fderiv_le_div_of_mapsTo_ball (fun y hy => ?_) (fun y hy => ?_) (inv_pos.2 hR0)
      · exact (h3 y (by simpa [dist_eq_norm] using (Metric.mem_ball.1 hy).le)).2.1
          |>.differentiableWithinAt
      · rw [Metric.mem_closedBall, dist_eq_norm]
        refine (norm_sub_le _ _).trans ?_
        have := (h3 y (by simpa [dist_eq_norm] using (Metric.mem_ball.1 hy).le)).2.2
        linarith [h4.2.2]
    refine h6.trans (le_of_eq ?_)
    rw [div_inv_eq_mul, hR]
    have h7 : W * W⁻¹ = 1 := mul_inv_cancel₀ hW0.ne'
    linear_combination 2 * M₃ * N * W⁻¹ ^ 4 * h7

/-- The integrals of the regularised integrand over two contours agree. -/
theorem integral_regulator_eq (h : GrowsAsDilog φ S C) (hS0 : ∀ x ∈ S, 0 ≤ x.im) (hr : 0 < r)
    (hS : ∀ κ ∈ Set.Icc (0 : ℝ) 1, ∀ t j x,
      ‖x - contourPoint (e₀ + κ • (e₁ - e₀)) (d₀ + κ • (d₁ - d₀)) t j‖ ≤ r → x ∈ S)
    (h₀ : Integrable fun t => dilogIntegrand φ A B c (contourPoint e₀ d₀ t))
    (h₁ : Integrable fun t => dilogIntegrand φ A B c (contourPoint e₁ d₁ t))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∫ t, dilogIntegrand φ A B c (contourPoint e₀ d₀ t) *
        regulator (Fintype.card ι + 5) η (contourPoint e₀ d₀ t) *
          ∏ j, (1 + d₀ j * ((t j).sign : ℝ) * I) =
      ∫ t, dilogIntegrand φ A B c (contourPoint e₁ d₁ t) *
        regulator (Fintype.card ι + 5) η (contourPoint e₁ d₁ t) *
          ∏ j, (1 + d₁ j * ((t j).sign : ℝ) * I) := by
  obtain ⟨M, hM⟩ := exists_bounds_regulator h hS0 hr hS h₀ h₁ hη0 hη1
  have key := integral_bentPoint_eq (e₀ := e₀) (d₀ := d₀) (e₁ := e₁) (d₁ := d₁) (C := M)
    (F := fun x => dilogIntegrand φ A B c x * regulator (Fintype.card ι + 5) η x) fun κ hκ u => by
      have := hM κ hκ fun j => u j * |u j|
      rwa [contourPoint_mul_abs, lineWeight_mul_abs] at this
  have h3 (e d : ι → ℝ) : ∫ t, dilogIntegrand φ A B c (contourPoint e d t) *
        regulator (Fintype.card ι + 5) η (contourPoint e d t) *
          ∏ j, (1 + d j * ((t j).sign : ℝ) * I) =
      ∫ u, dilogIntegrand φ A B c (bentPoint e d u) *
        regulator (Fintype.card ι + 5) η (bentPoint e d u) * ∏ j, bentDeriv d u j := by
    rw [integral_mul_abs]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [contourPoint_mul_abs, prod_bentDeriv, real_smul]
    ring
  rw [h3, h3, key]

/-- The sign of a real number is a measurable function. -/
theorem measurable_sign : Measurable Real.sign :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- The integrals of the regularised integrand tend to that of the integrand. -/
theorem tendsto_integral_regulator {e d : ι → ℝ} (hx : ∀ t j, 0 ≤ (contourPoint e d t j).im)
    (hi : Integrable fun t => dilogIntegrand φ A B c (contourPoint e d t)) (p : ℕ) :
    Filter.Tendsto (fun η : ℝ => ∫ t, dilogIntegrand φ A B c (contourPoint e d t) *
        regulator p η (contourPoint e d t) * ∏ j, (1 + d j * ((t j).sign : ℝ) * I))
      (nhdsWithin 0 (Set.Ioc 0 1)) (nhds (∫ t, dilogIntegrand φ A B c (contourPoint e d t) *
        ∏ j, (1 + d j * ((t j).sign : ℝ) * I))) := by
  have hc : Continuous (contourPoint e d) := continuous_pi fun j => by
    simp only [contourPoint]
    fun_prop
  have hm : Measurable fun t : ι → ℝ => ∏ j, (1 + d j * ((t j).sign : ℝ) * I) :=
    Finset.measurable_prod _ fun j _ => ((measurable_ofReal.comp (measurable_sign.comp
      (measurable_pi_apply j))).const_mul _ |>.mul_const I).const_add 1
  have hb (t : ι → ℝ) : ‖∏ j, (1 + d j * ((t j).sign : ℝ) * I)‖ ≤ ∏ j, (1 + |d j|) := by
    rw [norm_prod]
    refine prod_le_prod (fun j _ => norm_nonneg _) fun j _ => (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_I, mul_one, norm_mul, norm_real, norm_real, Real.norm_eq_abs]
    refine add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) ?_)
    rcases Real.sign_apply_eq (t j) with h | h | h <;> simp [h]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖dilogIntegrand φ A B c (contourPoint e d t)‖ * ∏ j, (1 + |d j|)) ?_ ?_
    (hi.norm.mul_const _) (.of_forall fun t => ?_)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    refine (hi.aestronglyMeasurable.mul ?_).mul hm.aestronglyMeasurable
    exact (continuous_iff_continuousAt.2 fun t => (differentiableAt_regulator hη.1 hη.2 (hx t)
      p).continuousAt.comp hc.continuousAt).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    refine .of_forall fun t => ?_
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _)
      (norm_regulator_le_one hη.1 hη.2 (hx t) p)) (hb t) (norm_nonneg _) (norm_nonneg _)
  · have := ((tendsto_regulator p (contourPoint e d t)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioc 0 1))).const_mul
        (dilogIntegrand φ A B c (contourPoint e d t))
    rw [mul_one] at this
    exact this.mul_const _

/-- **State integrals do not depend on their contour.** -/
theorem integral_contourPoint_eq (h : GrowsAsDilog φ S C) (hS0 : ∀ x ∈ S, 0 ≤ x.im) (hr : 0 < r)
    (hS : ∀ κ ∈ Set.Icc (0 : ℝ) 1, ∀ t j x,
      ‖x - contourPoint (e₀ + κ • (e₁ - e₀)) (d₀ + κ • (d₁ - d₀)) t j‖ ≤ r → x ∈ S)
    (h₀ : Integrable fun t => dilogIntegrand φ A B c (contourPoint e₀ d₀ t))
    (h₁ : Integrable fun t => dilogIntegrand φ A B c (contourPoint e₁ d₁ t)) :
    ∫ t, dilogIntegrand φ A B c (contourPoint e₀ d₀ t) * ∏ j, (1 + d₀ j * ((t j).sign : ℝ) * I) =
      ∫ t, dilogIntegrand φ A B c (contourPoint e₁ d₁ t) *
        ∏ j, (1 + d₁ j * ((t j).sign : ℝ) * I) := by
  have hx₀ (t : ι → ℝ) (j : ι) : 0 ≤ (contourPoint e₀ d₀ t j).im :=
    hS0 _ (hS 0 ⟨le_rfl, zero_le_one⟩ t j _ (by simpa using hr.le))
  have hx₁ (t : ι → ℝ) (j : ι) : 0 ≤ (contourPoint e₁ d₁ t j).im :=
    hS0 _ (hS 1 ⟨zero_le_one, le_rfl⟩ t j _ (by simpa using hr.le))
  have : (nhdsWithin (0 : ℝ) (Set.Ioc 0 1)).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT one_pos]
    infer_instance
  refine tendsto_nhds_unique (tendsto_integral_regulator hx₀ h₀ (Fintype.card ι + 5))
    ((tendsto_integral_regulator hx₁ h₁ (Fintype.card ι + 5)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (integral_regulator_eq h hS0 hr hS h₀ h₁ hη.1 hη.2).symm

end Independence

end Supplements.StateIntegral
