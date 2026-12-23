/-
Moving the contour of an integral in several complex variables.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Stokes' theorem for products of bent lines

An integral in several complex variables is taken over a product of lines whose ends may be turned
up.  If the integrand is holomorphic and decays on all the products between two of them, then the
integrals over the two agree.  The derivative of the integral in a parameter of the contour is the
integral of a divergence, which vanishes.  The lines are `t + i (e + d |t|)` with `t = u |u|`, so
that they are differentiable in `u`.

## Main results

* `Supplements.StateIntegral.integral_bentPoint_eq`: the integrals over two products agree.
-/

noncomputable section

open Complex Finset MeasureTheory

namespace Supplements.StateIntegral

variable {ι : Type*} [Fintype ι]

/-- The integral of a derivative in a fixed direction vanishes. -/
theorem integral_eq_zero_of_hasLineDerivAt {f f' : (ι → ℝ) → ℂ} {v : ι → ℝ} (hf : Integrable f)
    (hf' : Integrable f') (h : ∀ u, HasLineDerivAt ℝ f (f' u) u v) : ∫ u, f' u = 0 := by
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (ι → ℝ))) (f := f) (f' := f') (g := fun _ => (1 : ℂ))
    (g' := fun _ => 0) (v := v) (B := ContinuousLinearMap.mul ℝ ℂ) (by simpa using hf') (by simp)
    (by simpa using hf) (fun u _ => h u) fun u _ => hasDerivAt_const 0 1
  simpa using this

/-- A point of a product of bent lines: `t + i (e + d |t|)` in each variable, with `t = u |u|`. -/
def bentPoint (e d u : ι → ℝ) (j : ι) : ℂ :=
  (u j * |u j| : ℝ) + (e j + d j * u j ^ 2 : ℝ) * I

/-- The derivative of a point of a bent line in `u`. -/
def bentDeriv (d u : ι → ℝ) (j : ι) : ℂ :=
  (2 * |u j| : ℝ) + (2 * d j * u j : ℝ) * I

/-- The derivative of the signed square. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have : HasDerivAt (fun x : ℝ => -(x * x)) (-(1 * x + x * 1)) x :=
      ((hasDerivAt_id x).mul (hasDerivAt_id x)).neg
    refine (this.congr_deriv (by rw [abs_of_neg h]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with y hy
    rw [abs_of_neg hy]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, mul_zero, zero_add, sub_zero, smul_eq_mul]
    have : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      (continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (inv_mul_cancel_left₀ ht _).symm
  · have : HasDerivAt (fun x : ℝ => x * x) (1 * x + x * 1) x :=
      (hasDerivAt_id x).mul (hasDerivAt_id x)
    refine (this.congr_deriv (by rw [abs_of_pos h]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds h] with y hy
    rw [abs_of_pos hy]

/-- The weight with which integrands have to decay. -/
def bentWeight (u : ι → ℝ) : ℝ :=
  ∏ j, (1 + u j ^ 2)

/-- The weight is at least `1`. -/
theorem one_le_bentWeight (u : ι → ℝ) : 1 ≤ bentWeight u :=
  Finset.one_le_prod fun j _ => by nlinarith [sq_nonneg (u j)]

/-- The weight is at least each of its factors. -/
theorem le_bentWeight (u : ι → ℝ) (j : ι) : 1 + u j ^ 2 ≤ bentWeight u := by
  classical
  rw [bentWeight, ← Finset.mul_prod_erase univ _ (mem_univ j)]
  exact le_mul_of_one_le_right (by positivity)
    (Finset.one_le_prod fun k _ => by nlinarith [sq_nonneg (u k)])

/-- The inverse of the weight is integrable. -/
theorem integrable_inv_bentWeight : Integrable fun u : ι → ℝ => (bentWeight u)⁻¹ := by
  simp only [bentWeight, ← Finset.prod_inv_distrib]
  exact Integrable.fintype_prod fun _ => integrable_inv_one_add_sq

omit [Fintype ι] in
/-- The derivative of a point of a product of bent lines in one of the parameters. -/
theorem hasDerivAt_bentPoint_single [DecidableEq ι] (e d u : ι → ℝ) (j : ι) :
    HasDerivAt (fun τ : ℝ => bentPoint e d (u + τ • Pi.single j 1)) (Pi.single j (bentDeriv d u j))
      0 := by
  refine hasDerivAt_pi.2 fun k => ?_
  rcases eq_or_ne k j with rfl | h
  · have h1 : HasDerivAt (fun τ : ℝ => u k + τ) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (u k)
    have h2 : HasDerivAt (fun τ : ℝ => (u k + τ) * |u k + τ|) (2 * |u k|) 0 := by
      have := (hasDerivAt_mul_abs (u k + 0)).comp 0 h1
      simpa [Function.comp_def] using this
    have h3 : HasDerivAt (fun τ : ℝ => e k + d k * (u k + τ) ^ 2) (2 * d k * u k) 0 := by
      refine (((h1.pow 2).const_mul (d k)).const_add (e k)).congr_deriv ?_
      simp
      ring
    have h4 := h2.ofReal_comp.fun_add (h3.ofReal_comp.mul_const I)
    simpa [bentPoint, bentDeriv] using h4
  · simpa [bentPoint, h] using hasDerivAt_const (0 : ℝ) (bentPoint e d u k)

section Stokes

variable {F : (ι → ℂ) → ℂ} {e₀ d₀ e₁ d₁ : ι → ℝ} {C : ℝ}

/-- **Stokes' theorem for products of bent lines.**  If a holomorphic function of several variables
decays on all products of bent lines between two of them, then its integrals over the two agree. -/
theorem integral_bentPoint_eq
    (hF : ∀ κ ∈ Set.Icc (0 : ℝ) 1, ∀ u,
      let x := bentPoint (e₀ + κ • (e₁ - e₀)) (d₀ + κ • (d₁ - d₀)) u
      DifferentiableAt ℂ F x ∧ ‖F x‖ ≤ C * (bentWeight u)⁻¹ ^ 4 ∧
        ‖fderiv ℂ F x‖ ≤ C * (bentWeight u)⁻¹ ^ 4) :
    ∫ u, F (bentPoint e₀ d₀ u) * ∏ j, bentDeriv d₀ u j =
      ∫ u, F (bentPoint e₁ d₁ u) * ∏ j, bentDeriv d₁ u j := by
  classical
  -- the contours, moved back and forth
  set κ : ℝ → ℝ := fun s => Real.sin s ^ 2 with hκ
  set κ' : ℝ → ℝ := fun s => 2 * Real.sin s * Real.cos s with hκ'
  have hκd (s : ℝ) : HasDerivAt κ (κ' s) s := by
    refine ((Real.hasDerivAt_sin s).pow 2).congr_deriv ?_
    simp [hκ']
  have hκI (s : ℝ) : κ s ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, Real.sin_sq_le_one s⟩
  have hκ'1 (s : ℝ) : |κ' s| ≤ 1 := by
    simp only [hκ', ← Real.sin_two_mul]
    exact Real.abs_sin_le_one _
  set e : ℝ → ι → ℝ := fun s => e₀ + κ s • (e₁ - e₀) with he
  set d : ℝ → ι → ℝ := fun s => d₀ + κ s • (d₁ - d₀) with hd
  set X : ℝ → (ι → ℝ) → ι → ℂ := fun s u => bentPoint (e s) (d s) u with hX
  set Y : ℝ → (ι → ℝ) → ι → ℂ := fun s u => bentDeriv (d s) u with hY
  set V : ℝ → (ι → ℝ) → ι → ℂ := fun s u j =>
    (κ' s * ((e₁ j - e₀ j) + (d₁ j - d₀ j) * u j ^ 2) : ℝ) * I with hV
  set Z : ℝ → (ι → ℝ) → ι → ℂ := fun s u j => (κ' s * (2 * (d₁ j - d₀ j) * u j) : ℝ) * I with hZ
  have hXd (s : ℝ) (u : ι → ℝ) : HasDerivAt (fun s => X s u) (V s u) s := by
    refine hasDerivAt_pi.2 fun j => ?_
    have h1 : HasDerivAt (fun s => e s j + d s j * u j ^ 2)
        (κ' s * ((e₁ j - e₀ j) + (d₁ j - d₀ j) * u j ^ 2)) s := by
      have h2 := ((hκd s).mul_const (e₁ j - e₀ j)).const_add (e₀ j)
      have h3 := (((hκd s).mul_const (d₁ j - d₀ j)).const_add (d₀ j)).mul_const (u j ^ 2)
      refine (h2.fun_add h3).congr_deriv ?_
      ring
    exact (h1.ofReal_comp.mul_const I).const_add _
  have hYd (s : ℝ) (u : ι → ℝ) (j : ι) : HasDerivAt (fun s => Y s u j) (Z s u j) s := by
    have h1 : HasDerivAt (fun s => 2 * d s j * u j) (κ' s * (2 * (d₁ j - d₀ j) * u j)) s := by
      have h3 := ((((hκd s).mul_const (d₁ j - d₀ j)).const_add (d₀ j)).const_mul 2).mul_const (u j)
      refine h3.congr_deriv ?_
      ring
    exact (h1.ofReal_comp.mul_const I).const_add _
  -- the integrand, its derivative, and the functions of which this is the divergence
  set D : ι → ℝ → (ι → ℝ) → ℂ := fun j s u => fderiv ℂ F (X s u) (Pi.single j 1) with hD
  set P : ι → ℝ → (ι → ℝ) → ℂ := fun j s u => ∏ k ∈ univ.erase j, Y s u k with hP
  set H : ℝ → (ι → ℝ) → ℂ := fun s u => F (X s u) * ∏ j, Y s u j with hH
  set K : ι → ℝ → (ι → ℝ) → ℂ := fun j s u => F (X s u) * V s u j * P j s u with hK
  set T : ι → ℝ → (ι → ℝ) → ℂ := fun j s u =>
    (D j s u * Y s u j * V s u j + F (X s u) * Z s u j) * P j s u with hT
  have hFd (s : ℝ) (u : ι → ℝ) : HasFDerivAt F ((fderiv ℂ F (X s u)).restrictScalars ℝ) (X s u) :=
    (hF (κ s) (hκI s) u).1.hasFDerivAt.restrictScalars ℝ
  have hDv (s : ℝ) (u : ι → ℝ) (v : ι → ℂ) : fderiv ℂ F (X s u) v = ∑ j, D j s u * v j := by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show (Pi.single j (v j) : ι → ℂ) = v j • Pi.single j 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  have hHd (s : ℝ) (u : ι → ℝ) : HasDerivAt (fun s => H s u) (∑ j, T j s u) s := by
    have h1 := (hFd s u).comp_hasDerivAt s (hXd s u)
    have h2 := HasDerivAt.fun_finsetProd (u := univ) fun j (_ : j ∈ univ) => hYd s u j
    refine (h1.mul h2).congr_deriv ?_
    rw [ContinuousLinearMap.coe_restrictScalars', hDv, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
    simp only [hT, hP, smul_eq_mul, Function.comp_apply]
    ring
  have hKd (j : ι) (s : ℝ) (u : ι → ℝ) : HasLineDerivAt ℝ (K j s) (T j s u) u (Pi.single j 1) := by
    have h1 : HasDerivAt (fun τ : ℝ => F (X s (u + τ • Pi.single j 1))) (D j s u * Y s u j) 0 := by
      have h0 : X s (u + (0 : ℝ) • Pi.single j 1) = X s u := by simp
      have := (h0 ▸ hFd s u).comp_hasDerivAt (0 : ℝ) (hasDerivAt_bentPoint_single (e s) (d s) u j)
      refine this.congr_deriv ?_
      rw [ContinuousLinearMap.coe_restrictScalars', hDv, Finset.sum_eq_single j]
      · simp [hY]
      · intro k _ hk
        simp [hk]
      · simp
    have h2 : HasDerivAt (fun τ : ℝ => V s (u + τ • Pi.single j 1) j) (Z s u j) 0 := by
      have h0 : HasDerivAt (fun τ : ℝ => u j + τ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (u j)
      have h3 : HasDerivAt (fun τ : ℝ => κ' s * ((e₁ j - e₀ j) + (d₁ j - d₀ j) * (u j + τ) ^ 2))
          (κ' s * (2 * (d₁ j - d₀ j) * u j)) 0 := by
        refine ((((h0.pow 2).const_mul (d₁ j - d₀ j)).const_add (e₁ j - e₀ j)).const_mul
          (κ' s)).congr_deriv ?_
        simp only [add_zero, mul_one, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
        ring
      simpa [hV, hZ] using h3.ofReal_comp.mul_const I
    have h3 (τ : ℝ) : P j s (u + τ • Pi.single j 1) = P j s u :=
      prod_congr rfl fun k hk => by simp [hY, bentDeriv, ne_of_mem_erase hk]
    have h4 := (h1.fun_mul h2).mul_const (P j s u)
    simp only [zero_smul, add_zero] at h4
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun τ => ?_)
    · simp only [hT]
    · simp only [hK, h3]
  -- bounds
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ j, |e₁ j - e₀ j| + |d₁ j - d₀ j| + |d₀ j| ≤ M :=
    ⟨_, fun j => single_le_sum (f := fun j => |e₁ j - e₀ j| + |d₁ j - d₀ j| + |d₀ j|)
      (fun j _ => by positivity) (mem_univ j)⟩
  set N : ℝ := |M| + |M| + 2 with hN
  have hN1 : 1 ≤ N := by linarith [abs_nonneg M]
  have hu (x : ℝ) : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hds (s : ℝ) (j : ι) : |d s j| ≤ |M| := by
    have h1 : |κ s * (d₁ j - d₀ j)| ≤ |d₁ j - d₀ j| := by
      rw [abs_mul, abs_of_nonneg (hκI s).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hκI s).2
    have h2 := abs_add_le (d₀ j) (κ s * (d₁ j - d₀ j))
    have h3 := hM j
    have h4 := le_abs_self M
    have h5 := abs_nonneg (e₁ j - e₀ j)
    change |d₀ j + κ s * (d₁ j - d₀ j)| ≤ |M|
    linarith
  have hYb (s : ℝ) (u : ι → ℝ) (j : ι) : ‖Y s u j‖ ≤ N * (1 + u j ^ 2) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_mul, abs_abs, abs_two]
    have h1 := hds s j
    have h2 := hu (u j)
    have h3 := abs_nonneg (u j)
    have h4 := abs_nonneg M
    nlinarith [mul_le_mul_of_nonneg_right h1 h3, mul_le_mul_of_nonneg_left h2 h4]
  have hVb (s : ℝ) (u : ι → ℝ) (j : ι) : ‖V s u j‖ ≤ N * (1 + u j ^ 2) := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hκ'1 s)).trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (u j))]
    have h3 := hM j
    have h4 := le_abs_self M
    have h5 := abs_nonneg (e₁ j - e₀ j)
    have h6 := abs_nonneg (d₁ j - d₀ j)
    have h7 := abs_nonneg (d₀ j)
    nlinarith [sq_nonneg (u j)]
  have hZb (s : ℝ) (u : ι → ℝ) (j : ι) : ‖Z s u j‖ ≤ N * (1 + u j ^ 2) := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hκ'1 s)).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    have h2 := hu (u j)
    have h3 := hM j
    have h4 := le_abs_self M
    have h5 := abs_nonneg (e₁ j - e₀ j)
    have h6 := abs_nonneg (d₁ j - d₀ j)
    have h7 := abs_nonneg (d₀ j)
    nlinarith [mul_le_mul_of_nonneg_left h2 h6, sq_nonneg (u j)]
  have hN0 : 0 ≤ N := by linarith
  set B : ℝ := N ^ Fintype.card ι with hB
  have hB0 : 0 ≤ B := by positivity
  have hprod (u : ι → ℝ) : ∏ j, N * (1 + u j ^ 2) = B * bentWeight u := by
    rw [prod_mul_distrib, prod_const, card_univ, hB, bentWeight]
  have hYp (s : ℝ) (u : ι → ℝ) : ‖∏ j, Y s u j‖ ≤ B * bentWeight u := by
    rw [norm_prod, ← hprod]
    exact prod_le_prod (fun j _ => norm_nonneg _) fun j _ => hYb s u j
  have hPp (j : ι) (s : ℝ) (u : ι → ℝ) : ‖P j s u‖ ≤ B * bentWeight u := by
    rw [hP, norm_prod, ← hprod, ← Finset.mul_prod_erase univ _ (mem_univ j)]
    refine (prod_le_prod (fun j _ => norm_nonneg _) fun j _ => hYb s u j).trans
      (le_mul_of_one_le_left (prod_nonneg fun j _ => by positivity) ?_)
    nlinarith [sq_nonneg (u j)]
  have hw (u : ι → ℝ) (j : ι) : N * (1 + u j ^ 2) ≤ N * bentWeight u :=
    mul_le_mul_of_nonneg_left (le_bentWeight u j) hN0
  have hw1 (u : ι → ℝ) := one_le_bentWeight u
  have hw0 (u : ι → ℝ) : 0 < bentWeight u := one_pos.trans_le (hw1 u)
  have hFb (s : ℝ) (u : ι → ℝ) : ‖F (X s u)‖ ≤ C * (bentWeight u)⁻¹ ^ 4 := (hF (κ s) (hκI s) u).2.1
  have hDb (j : ι) (s : ℝ) (u : ι → ℝ) : ‖D j s u‖ ≤ C * (bentWeight u)⁻¹ ^ 4 := by
    refine ((fderiv ℂ F (X s u)).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact (hF (κ s) (hκI s) u).2.2
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hFb 0 0)
    exact nonneg_of_mul_nonneg_left this (pow_pos (inv_pos.2 (hw0 0)) 4)
  have hr (u : ι → ℝ) : 0 ≤ (bentWeight u)⁻¹ ∧ (bentWeight u)⁻¹ ≤ 1 ∧
      bentWeight u * (bentWeight u)⁻¹ = 1 :=
    ⟨(inv_pos.2 (hw0 u)).le, inv_le_one_of_one_le₀ (hw1 u), mul_inv_cancel₀ (hw0 u).ne'⟩
  have hHb (s : ℝ) (u : ι → ℝ) : ‖H s u‖ ≤ C * B * (bentWeight u)⁻¹ := by
    obtain ⟨h1, h2, h3⟩ := hr u
    rw [hH, norm_mul]
    refine (mul_le_mul (hFb s u) (hYp s u) (norm_nonneg _) (by positivity)).trans ?_
    calc C * (bentWeight u)⁻¹ ^ 4 * (B * bentWeight u)
        = C * B * ((bentWeight u)⁻¹ ^ 3 * (bentWeight u * (bentWeight u)⁻¹)) := by ring
      _ ≤ C * B * (bentWeight u)⁻¹ := by
        rw [h3, mul_one]
        gcongr
        exact pow_le_of_le_one h1 h2 three_ne_zero
  have hKb (j : ι) (s : ℝ) (u : ι → ℝ) : ‖K j s u‖ ≤ C * N * B * (bentWeight u)⁻¹ := by
    obtain ⟨h1, h2, h3⟩ := hr u
    have h0 := hw0 u
    rw [hK, norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul (hFb s u) ((hVb s u j).trans (hw u j)) (norm_nonneg _)
      (by positivity)) (hPp j s u) (norm_nonneg _) (by positivity)).trans ?_
    calc C * (bentWeight u)⁻¹ ^ 4 * (N * bentWeight u) * (B * bentWeight u)
        = C * N * B * ((bentWeight u)⁻¹ ^ 2 * (bentWeight u * (bentWeight u)⁻¹) ^ 2) := by ring
      _ ≤ C * N * B * (bentWeight u)⁻¹ := by
        rw [h3, one_pow, mul_one]
        gcongr
        exact pow_le_of_le_one h1 h2 two_ne_zero
  have hTb (j : ι) (s : ℝ) (u : ι → ℝ) : ‖T j s u‖ ≤ C * (N * N + N) * B * (bentWeight u)⁻¹ := by
    obtain ⟨h1, h2, h3⟩ := hr u
    have h0 := hw0 u
    rw [hT, norm_mul]
    have h4 : ‖D j s u * Y s u j * V s u j + F (X s u) * Z s u j‖ ≤
        C * (bentWeight u)⁻¹ ^ 4 * (N * bentWeight u) * (N * bentWeight u) +
          C * (bentWeight u)⁻¹ ^ 4 * (N * bentWeight u) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (D j s u * Y s u j), norm_mul (D j s u), norm_mul (F (X s u))]
      exact add_le_add (mul_le_mul (mul_le_mul (hDb j s u) ((hYb s u j).trans (hw u j))
        (norm_nonneg _) (by positivity)) ((hVb s u j).trans (hw u j)) (norm_nonneg _)
        (by positivity)) (mul_le_mul (hFb s u) ((hZb s u j).trans (hw u j)) (norm_nonneg _)
        (by positivity))
    refine (mul_le_mul h4 (hPp j s u) (norm_nonneg _) (by positivity)).trans ?_
    calc (C * (bentWeight u)⁻¹ ^ 4 * (N * bentWeight u) * (N * bentWeight u) +
          C * (bentWeight u)⁻¹ ^ 4 * (N * bentWeight u)) * (B * bentWeight u)
        = C * (N * N) * B * ((bentWeight u)⁻¹ * (bentWeight u * (bentWeight u)⁻¹) ^ 3) +
          C * N * B * ((bentWeight u)⁻¹ ^ 2 * (bentWeight u * (bentWeight u)⁻¹) ^ 2) := by ring
      _ ≤ C * (N * N) * B * (bentWeight u)⁻¹ + C * N * B * (bentWeight u)⁻¹ := by
        rw [h3, one_pow, one_pow, mul_one, mul_one]
        gcongr
        exact pow_le_of_le_one h1 h2 two_ne_zero
      _ = _ := by ring
  -- measurability
  have hXc (s : ℝ) : Continuous (X s) := continuous_pi fun j => by
    simp only [hX, bentPoint]
    fun_prop
  have hYc (s : ℝ) (j : ι) : Continuous fun u => Y s u j := by
    simp only [hY, bentDeriv]
    fun_prop
  have hFc (s : ℝ) : Continuous fun u => F (X s u) := continuous_iff_continuousAt.2 fun u =>
    (hF (κ s) (hκI s) u).1.continuousAt.comp (f := X s) (hXc s).continuousAt
  have hPc (j : ι) (s : ℝ) : Continuous (P j s) := continuous_finsetProd _ fun k _ => hYc s k
  have hVc (s : ℝ) (j : ι) : Continuous fun u => V s u j := by
    simp only [hV]
    fun_prop
  have hZc (s : ℝ) (j : ι) : Continuous fun u => Z s u j := by
    simp only [hZ]
    fun_prop
  have hHc (s : ℝ) : Continuous (H s) := (hFc s).mul (continuous_finsetProd _ fun k _ => hYc s k)
  have hKc (j : ι) (s : ℝ) : Continuous (K j s) := ((hFc s).mul (hVc s j)).mul (hPc j s)
  have hTm (j : ι) (s : ℝ) : Measurable (T j s) :=
    ((((measurable_fderiv_apply_const ℂ F (Pi.single j 1)).comp (hXc s).measurable).mul
      (hYc s j).measurable).mul (hVc s j).measurable |>.add
        ((hFc s).measurable.mul (hZc s j).measurable)).mul (hPc j s).measurable
  -- the conclusion
  have hKi (j : ι) (s : ℝ) : Integrable (K j s) :=
    (integrable_inv_bentWeight.const_mul _).mono' (hKc j s).aestronglyMeasurable
      (.of_forall (hKb j s))
  have hTi (j : ι) (s : ℝ) : Integrable (T j s) :=
    (integrable_inv_bentWeight.const_mul _).mono' (hTm j s).aestronglyMeasurable
      (.of_forall (hTb j s))
  have hHi (s : ℝ) : Integrable (H s) :=
    (integrable_inv_bentWeight.const_mul _).mono' (hHc s).aestronglyMeasurable
      (.of_forall (hHb s))
  have hΨ (s : ℝ) : HasDerivAt (fun s => ∫ u, H s u) 0 s := by
    have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := H)
      (F' := fun s u => ∑ j, T j s u) (x₀ := s) (s := Set.univ)
      (bound := fun u => ∑ _j : ι, C * (N * N + N) * B * (bentWeight u)⁻¹) Filter.univ_mem
      (.of_forall fun s => (hHc s).aestronglyMeasurable) (hHi s)
      (Finset.measurable_sum _ fun j _ => hTm j s).aestronglyMeasurable
      (.of_forall fun u s _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => hTb j s u))
      (integrable_finsetSum _ fun j _ => integrable_inv_bentWeight.const_mul _)
      (.of_forall fun u s _ => hHd s u)).2
    refine h.congr_deriv ?_
    rw [integral_finsetSum _ fun j _ => hTi j s]
    exact sum_eq_zero fun j _ => integral_eq_zero_of_hasLineDerivAt (hKi j s) (hTi j s) (hKd j s)
  have key := is_const_of_deriv_eq_zero (fun s => (hΨ s).differentiableAt) (fun s => (hΨ s).deriv)
    0 (Real.pi / 2)
  simpa [hH, hX, hY, he, hd, hκ] using key

end Stokes

end Supplements.StateIntegral
