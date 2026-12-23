/-
Differentiation and the inverse of the divergence on the Wiener algebras of the four-torus.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.GaugeGroup
import Canon.Lemmas.Gauge.Uhlenbeck.Wiener
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Operators on the Wiener algebras

On the coefficients the partial derivative `∂ᵢ` is the multiplier `2 π i nᵢ`, and the operator
`Gauge.Uhlenbeck.Wiener.invDiv` sends a form `F` to `Δ⁻¹ d⋆ F`, with the sign for which it is
inverse to the exterior derivative on functions of mean zero.

## Main results

* `Gauge.Uhlenbeck.Wiener.hasDerivAt_eval_line`: the multiplier is the partial derivative.
* `Gauge.Uhlenbeck.Wiener.invDiv_deriv`: `invDiv` inverts the gradient on mean zero functions.
* `Gauge.Uhlenbeck.Wiener.sum_mul_coef_eq_zero_of_invDiv_eq_zero`: its kernel consists of the
  divergence free forms.
* `Gauge.Uhlenbeck.Wiener.eval_multiplier_mem`: a multiplier with conjugation symmetry preserves
  functions with values in a real subspace.
-/

open scoped ENNReal NNReal Real ComplexConjugate

noncomputable section

namespace Gauge.Uhlenbeck.Wiener

open FloerAnalysis.Beltrami (phase norm_phase dot dot_apply dot_single)

variable {𝔹 : Type*} [CStarAlgebra 𝔹] {s : ℕ}

/-- The symbol of `∂ᵢ`. -/
def derivSymbol (i : Fin 4) (n : Fin 4 → ℤ) : ℂ :=
  2 * π * Complex.I * (n i : ℂ)

/-- The symbol of the `i`-th component of `invDiv`; it vanishes at `n = 0`. -/
def invDivSymbol (i : Fin 4) (n : Fin 4 → ℤ) : ℂ :=
  -Complex.I * (((n i : ℝ) / (2 * π * ∑ j, (n j : ℝ) ^ 2) : ℝ) : ℂ)

/-- The bound on the symbol of a derivative. -/
theorem nnnorm_derivSymbol_le (i : Fin 4) (n : Fin 4 → ℤ) :
    ‖derivSymbol i n‖₊ ≤ (2 * NNReal.pi) * wt n := by
  rw [← NNReal.coe_le_coe]
  simp only [coe_nnnorm, derivSymbol, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast,
    NNReal.coe_mul, NNReal.coe_real_pi, wt, NNReal.coe_add, NNReal.coe_one, NNReal.coe_ofNat]
  gcongr
  have := norm_le_pi_norm n i
  rw [Int.norm_eq_abs] at this
  linarith

/-- A component of an index is bounded by the sum of the squares over the norm. -/
theorem sq_norm_le_sum_sq (n : Fin 4 → ℤ) : ‖n‖ ^ 2 ≤ ∑ j, (n j : ℝ) ^ 2 := by
  obtain ⟨j, hj⟩ : ∃ j, ‖n‖ = ‖n j‖ := by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖n j‖) Finset.univ_nonempty
    exact ⟨j, le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun k => hj k (Finset.mem_univ k)) (norm_le_pi_norm n j)⟩
  rw [hj, Int.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (f := fun j => (n j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ j)

/-- The bound on the symbol of the inverse of the divergence. -/
theorem wt_mul_nnnorm_invDivSymbol_le (i : Fin 4) (n : Fin 4 → ℤ) :
    wt n * ‖invDivSymbol i n‖₊ ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_mul, coe_nnnorm, invDivSymbol, norm_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, wt, NNReal.coe_add, NNReal.coe_one]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ ‖n‖ := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hn
      refine le_trans ?_ (norm_le_pi_norm n j)
      rw [Int.norm_eq_abs]
      exact_mod_cast Int.one_le_abs hj
    have h2 := sq_norm_le_sum_sq n
    have h3 : |(n i : ℝ)| ≤ ‖n‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm n i
    have hpos : 0 < ∑ j, (n j : ℝ) ^ 2 := by nlinarith
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * π * ∑ j, (n j : ℝ) ^ 2 by positivity),
      ← mul_div_assoc, div_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + ‖n‖ by positivity),
      Real.pi_gt_three, mul_nonneg (show (0 : ℝ) ≤ π - 3 by linarith [Real.pi_gt_three]) hpos.le]

/-- The multiplier `2 π i nᵢ`, lowering the weight by one. -/
def deriv (i : Fin 4) : Wiener 𝔹 (s + 1) →L[ℂ] Wiener 𝔹 s :=
  multiplier (derivSymbol i) (2 * NNReal.pi) fun n => by
    rw [zpow_natCast, zpow_natCast, pow_succ]
    calc wt n ^ s * ‖derivSymbol i n‖₊ ≤ wt n ^ s * (2 * NNReal.pi * wt n) := by
          gcongr; exact nnnorm_derivSymbol_le i n
      _ = _ := by ring

/-- The inclusion of weight `s + 1` in weight `s`. -/
def incl : Wiener 𝔹 (s + 1) →L[ℂ] Wiener 𝔹 s :=
  multiplier (fun _ => 1) 1 fun n => by
    rw [zpow_natCast, zpow_natCast, nnnorm_one, mul_one, one_mul]
    exact pow_le_pow_right₀ (one_le_wt n) (Nat.le_succ s)

/-- The inverse of the gradient `Δ⁻¹ d⋆`, raising the weight by one. -/
def invDiv : (Fin 4 → Wiener 𝔹 s) →L[ℂ] Wiener 𝔹 (s + 1) :=
  ∑ i, (multiplier (invDivSymbol i) 1 fun n => by
    rw [zpow_natCast, zpow_natCast, one_mul, pow_succ, mul_assoc]
    exact mul_le_of_le_one_right zero_le (wt_mul_nnnorm_invDivSymbol_le i n)).comp
    (ContinuousLinearMap.proj i)

@[simp]
theorem coef_deriv (i : Fin 4) (f : Wiener 𝔹 (s + 1)) :
    coef (deriv i f) = fun n => derivSymbol i n • coef f n :=
  coef_multiplier _ _ _ f

@[simp]
theorem coef_incl (f : Wiener 𝔹 (s + 1)) : coef (incl f) = coef f := by
  rw [incl, coef_multiplier]
  simp

/-- The coefficients of a finite sum. -/
theorem coef_sum {ι : Type*} (t : Finset ι) (f : ι → Wiener 𝔹 s) :
    coef (∑ i ∈ t, f i) = ∑ i ∈ t, coef (f i) :=
  map_sum (AddMonoidHom.mk' (coef (𝔹 := 𝔹) (s := s)) coef_add) f t

theorem coef_invDiv (F : Fin 4 → Wiener 𝔹 s) :
    coef (invDiv F) = fun n => ∑ i, invDivSymbol i n • coef (F i) n := by
  funext n
  simp only [invDiv, sum_apply, ContinuousLinearMap.comp_apply, coef_sum,
    coef_multiplier, ContinuousLinearMap.proj_apply, Finset.sum_apply]

/-- The inclusion commutes with evaluation. -/
theorem eval_incl (x : Fin 4 → ℝ) (f : Wiener 𝔹 (s + 1)) : eval x (incl f) = eval x f := by
  rw [eval_apply, eval_apply, coef_incl]

/-- The inclusion is multiplicative. -/
theorem incl_mul (f g : Wiener 𝔹 (s + 1)) : incl (f * g) = incl f * incl g :=
  eval_ext fun x => by simp only [eval_incl, eval_mul]

/-- The inclusion preserves one. -/
theorem incl_one : incl (1 : Wiener 𝔹 (s + 1)) = 1 :=
  eval_ext fun x => by simp only [eval_incl, eval_one]

/-- The symbols of the gradient and of the inverse of the divergence are inverse to each other
away from zero. -/
theorem sum_invDivSymbol_mul_derivSymbol {n : Fin 4 → ℤ} (hn : n ≠ 0) :
    ∑ i, invDivSymbol i n * derivSymbol i n = 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hn
  have hpos : 0 < ∑ j, (n j : ℝ) ^ 2 :=
    lt_of_lt_of_le (by positivity [show (n j : ℝ) ≠ 0 from Int.cast_ne_zero.2 hj])
      (Finset.single_le_sum (f := fun j => (n j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ j))
  have h : ∀ i, invDivSymbol i n * derivSymbol i n =
      ((((n i : ℝ) ^ 2) / ∑ j, (n j : ℝ) ^ 2 : ℝ) : ℂ) := fun i => by
    simp only [invDivSymbol, derivSymbol]
    push_cast
    field_simp [Real.pi_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  simp only [h, ← Complex.ofReal_sum, ← Finset.sum_div, div_self hpos.ne', Complex.ofReal_one]

/-- The inverse divergence of a gradient is the function minus its mean. -/
theorem invDiv_deriv (f : Wiener 𝔹 (s + 1)) (hf : coef f 0 = 0) :
    invDiv (fun i => deriv i f) = f := by
  ext n
  simp only [coef_invDiv, coef_deriv, smul_smul, ← Finset.sum_smul]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [hf, smul_zero]
  · rw [sum_invDivSymbol_mul_derivSymbol hn, one_smul]

/-- The value at zero of the coefficients of `invDiv` is zero. -/
theorem coef_invDiv_zero (F : Fin 4 → Wiener 𝔹 s) : coef (invDiv F) 0 = 0 := by
  simp [coef_invDiv, invDivSymbol]

/-- A form in the kernel of `invDiv` is divergence free. -/
theorem sum_mul_coef_eq_zero_of_invDiv_eq_zero {F : Fin 4 → Wiener 𝔹 s} (h : invDiv F = 0)
    (n : Fin 4 → ℤ) : ∑ i, derivSymbol i n • coef (F i) n = 0 := by
  have hn := congrFun (congrArg coef h) n
  rw [coef_invDiv, coef_zero, Pi.zero_apply] at hn
  have hsym : ∀ i, derivSymbol i n =
      ((-(2 * π) ^ 2 * ∑ j, (n j : ℝ) ^ 2 : ℝ) : ℂ) * invDivSymbol i n := fun i => by
    rcases eq_or_ne (∑ j, (n j : ℝ) ^ 2) 0 with h0 | h0
    · have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (n j : ℝ)).1 h0 i
        (Finset.mem_univ i)
      simp [derivSymbol, invDivSymbol, h0, (pow_eq_zero_iff two_ne_zero).1 this]
      simpa using this
    · simp only [derivSymbol, invDivSymbol]
      push_cast
      have : (∑ j, (n j : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h0
      field_simp [Real.pi_ne_zero]
  simp only [hsym, mul_smul, ← Finset.smul_sum, hn, smul_zero]

/-- The multiplier `2 π i nᵢ` is the partial derivative. -/
theorem hasDerivAt_eval_line (i : Fin 4) (f : Wiener 𝔹 (s + 1)) (x : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => eval (x + t • (Pi.single i 1 : Fin 4 → ℝ)) f)
      (eval x (deriv i f)) 0 := by
  set e : Fin 4 → ℝ := Pi.single i 1 with he
  have hd : ∀ n (t : ℝ), HasDerivAt (fun t : ℝ => phase n (x + t • e) • coef f n)
      (phase n (x + t • e) • derivSymbol i n • coef f n) t := by
    intro n t
    have hphase : ∀ t : ℝ, phase n (x + t • e) =
        Complex.exp (2 * π * Complex.I * (dot n x : ℂ) + derivSymbol i n * t) := fun t => by
      rw [phase, map_add, map_smul, he, dot_single, smul_eq_mul, derivSymbol]
      push_cast
      ring_nf
    have h := ((((hasDerivAt_id (t : ℂ)).const_mul (derivSymbol i n)).const_add
      (2 * π * Complex.I * (dot n x : ℂ))).cexp.comp_ofReal).smul_const (coef f n)
    simp only [id, mul_one] at h
    simp only [← hphase] at h
    rwa [mul_smul] at h
  have hbound : Summable fun n => ‖derivSymbol i n • coef f n‖ := by
    simpa using summable_norm_coef (deriv i f)
  have h := hasDerivAt_tsum hbound (fun n t => hd n t)
    (fun n t => le_of_eq (by rw [norm_smul, norm_phase, one_mul]))
    ((summable_norm_smul_phase (summable_norm_coef f) (x + (0 : ℝ) • e)).of_norm) 0
  simpa [eval_apply, series] using h

variable [FiniteDimensional ℂ 𝔹]

/-- A real functional is the real part of a complex linear one. -/
theorem exists_complex_functional (φ : 𝔹 →ₗ[ℝ] ℝ) :
    ∃ Φ : 𝔹 →L[ℂ] ℂ, ∀ v, (Φ v).re = φ v := by
  refine ⟨LinearMap.toContinuousLinearMap (Module.Dual.extendRCLike φ), fun v => ?_⟩
  simp [Module.Dual.extendRCLike_apply]

omit [FiniteDimensional ℂ 𝔹] in
/-- The conjugated and reflected family of an absolutely summable family is absolutely
summable. -/
theorem summable_norm_conj_neg {d : (Fin 4 → ℤ) → ℂ} (hd : Summable fun n => ‖d n‖) :
    Summable fun n => ‖conj (d (-n))‖ := by
  have h := (Equiv.neg (Fin 4 → ℤ)).summable_iff (f := fun n => ‖d n‖) |>.2 hd
  exact h.congr fun n => (RCLike.norm_conj _).symm

omit [FiniteDimensional ℂ 𝔹] in
/-- The series of the conjugated and reflected family is the conjugate series. -/
theorem series_conj_neg (d : (Fin 4 → ℤ) → ℂ) (y : Fin 4 → ℝ) :
    series (fun n => conj (d (-n))) y = conj (series d y) := by
  rw [series, series, Complex.conj_tsum,
    ← (Equiv.neg (Fin 4 → ℤ)).tsum_eq fun n => conj (phase n y • d n)]
  refine tsum_congr fun n => ?_
  rw [Equiv.neg_apply, smul_eq_mul, smul_eq_mul, map_mul, phase, phase, ← Complex.exp_conj]
  congr 2
  simp [dot_apply, Complex.conj_ofReal, Complex.conj_ofNat]

/-- A multiplier with conjugation symmetry preserves functions with values in a real subspace. -/
theorem eval_multiplier_mem {s' : ℕ} {𝔤 : Submodule ℝ 𝔹} {σ : (Fin 4 → ℤ) → ℂ}
    {C : ℝ≥0} (hσ : ∀ n, wt n ^ (s' : ℤ) * ‖σ n‖₊ ≤ C * wt n ^ (s : ℤ))
    (hsym : ∀ n, σ (-n) = conj (σ n)) {f : Wiener 𝔹 s} (hf : ∀ x, eval x f ∈ 𝔤)
    (x : Fin 4 → ℝ) : eval x (multiplier σ C hσ f) ∈ 𝔤 := by
  by_contra hx
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hφ0 : ∀ v ∈ 𝔤, φ v = 0 := fun v hv => by
    have := Submodule.mem_map_of_mem (f := φ) hv
    rwa [hφ, Submodule.mem_bot] at this
  obtain ⟨Φ, hΦ⟩ := exists_complex_functional φ
  have hsumm : ∀ {r : ℕ} (g : Wiener 𝔹 r), Summable fun n => ‖Φ (coef g n)‖ := fun g =>
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => Φ.le_opNorm _)
      ((summable_norm_coef g).mul_left _)
  have hconj : ∀ {r : ℕ} (g : Wiener 𝔹 r) (y : Fin 4 → ℝ),
      series (fun n => Φ (coef g n) + conj (Φ (coef g (-n)))) y =
        ((2 * φ (eval y g) : ℝ) : ℂ) := by
    intro r g y
    have h1 := (summable_norm_smul_phase (hsumm g) y).of_norm
    have h2 := (summable_norm_smul_phase (summable_norm_conj_neg (d := fun n => Φ (coef g n)) (hsumm g)) y).of_norm
    have hsplit : series (fun n => Φ (coef g n) + conj (Φ (coef g (-n)))) y =
        series (fun n => Φ (coef g n)) y + series (fun n => conj (Φ (coef g (-n)))) y := by
      rw [series, series, series, ← h1.tsum_add h2]
      exact tsum_congr fun n => smul_add _ _ _
    rw [hsplit, series_conj_neg (fun n => Φ (coef g n)), Complex.add_conj, ← map_series Φ (summable_norm_coef g), hΦ]
    push_cast
    rfl
  have hzero : (fun n => Φ (coef f n) + conj (Φ (coef f (-n)))) = 0 := by
    have h1 : Summable fun n => ‖Φ (coef f n) + conj (Φ (coef f (-n)))‖ :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => norm_add_le _ _)
        ((hsumm f).add (summable_norm_conj_neg (d := fun n => Φ (coef f n)) (hsumm f)))
    have h2 : Summable fun n : Fin 4 → ℤ => ‖(0 : (Fin 4 → ℤ) → ℂ) n‖ := by simp [summable_zero]
    refine series_injective h1 h2 (funext fun y => ?_)
    rw [hconj, hφ0 _ (hf y)]
    simp [series]
  have hout : (fun n => Φ (coef (multiplier σ C hσ f) n) +
      conj (Φ (coef (multiplier σ C hσ f) (-n)))) = 0 := by
    funext n
    have := congrFun hzero n
    simp only [Pi.zero_apply] at this ⊢
    simp only [coef_multiplier, map_smul, smul_eq_mul, map_mul, hsym, RingHomCompTriple.comp_apply,
      RingHom.id_apply, ← mul_add, this, mul_zero]
  have := hconj (multiplier σ C hσ f) x
  rw [hout] at this
  apply hφx
  have h2 : ((2 * φ (eval x (multiplier σ C hσ f)) : ℝ) : ℂ) = 0 := by
    rw [← this]; simp [series]
  simpa using h2

end Gauge.Uhlenbeck.Wiener
