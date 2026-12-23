/-
The weighted Wiener algebras of functions on the four-torus.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Series
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Weighted Wiener algebras on the four-torus

For a finite-dimensional C⋆-algebra `𝔹` the space `Gauge.Uhlenbeck.Wiener 𝔹 s` consists of the
families of Fourier coefficients of finite mass of weight `s`.  With the convolution it is a Banach
algebra, evaluation at a point is a continuous homomorphism of algebras, and multipliers of the
appropriate order act as continuous linear maps between these spaces.

## Main definitions

* `Gauge.Uhlenbeck.Wiener`, `Gauge.Uhlenbeck.Wiener.coef`, `Gauge.Uhlenbeck.Wiener.mk`: the
  spaces and the passage to and from families of coefficients.
* `Gauge.Uhlenbeck.Wiener.eval`: evaluation at a point.
* `Gauge.Uhlenbeck.Wiener.multiplier`: multiplication of the coefficients by a scalar family.
-/

open scoped ENNReal NNReal lp

noncomputable section

namespace Gauge.Uhlenbeck

variable (𝔹 : Type*) [CStarAlgebra 𝔹]

/-- The Wiener space of weight `s`: families of coefficients of finite mass of weight `s`, stored
as the absolutely summable family of the weighted coefficients. -/
def Wiener (_s : ℕ) : Type _ :=
  lp (fun _ : Fin 4 → ℤ => 𝔹) 1

namespace Wiener

variable {𝔹} {s s' : ℕ}

instance : NormedAddCommGroup (Wiener 𝔹 s) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : Fin 4 → ℤ => 𝔹) 1))

instance : NormedSpace ℂ (Wiener 𝔹 s) :=
  inferInstanceAs (NormedSpace ℂ (lp (fun _ : Fin 4 → ℤ => 𝔹) 1))

instance : CompleteSpace (Wiener 𝔹 s) :=
  inferInstanceAs (CompleteSpace (lp (fun _ : Fin 4 → ℤ => 𝔹) 1))

/-- The underlying weighted family. -/
def raw (f : Wiener 𝔹 s) : lp (fun _ : Fin 4 → ℤ => 𝔹) 1 :=
  f

/-- The power of the weight as a complex scalar. -/
def wtC (s : ℕ) (n : Fin 4 → ℤ) : ℂ :=
  (((wt n ^ s : ℝ≥0) : ℝ) : ℂ)

/-- The complex weight is not zero. -/
theorem wtC_ne_zero (s : ℕ) (n : Fin 4 → ℤ) : wtC s n ≠ 0 := by
  simp [wtC, pow_eq_zero_iff', wt_ne_zero n]

/-- The modulus of the complex weight. -/
theorem enorm_wtC (s : ℕ) (n : Fin 4 → ℤ) : ‖wtC s n‖ₑ = ↑(wt n ^ s) := by
  rw [enorm_eq_nnnorm, ENNReal.coe_inj]
  exact NNReal.eq (by rw [coe_nnnorm, wtC, Complex.norm_real, Real.norm_of_nonneg NNReal.zero_le_coe])

/-- The Fourier coefficients of an element of a Wiener space. -/
def coef (f : Wiener 𝔹 s) (n : Fin 4 → ℤ) : 𝔹 :=
  (wtC s n)⁻¹ • raw f n

/-- Elements with the same coefficients are equal. -/
@[ext]
theorem ext {f g : Wiener 𝔹 s} (h : ∀ n, coef f n = coef g n) : f = g := by
  apply lp.ext
  funext n
  exact smul_right_injective 𝔹 (inv_ne_zero (wtC_ne_zero s n)) (h n)

@[simp]
theorem coef_zero : coef (0 : Wiener 𝔹 s) = 0 := by
  funext n; exact smul_zero _

@[simp]
theorem coef_add (f g : Wiener 𝔹 s) : coef (f + g) = coef f + coef g := by
  funext n; exact smul_add _ _ _

@[simp]
theorem coef_neg (f : Wiener 𝔹 s) : coef (-f) = -coef f := by
  funext n; exact smul_neg _ _

@[simp]
theorem coef_sub (f g : Wiener 𝔹 s) : coef (f - g) = coef f - coef g := by
  funext n; exact smul_sub _ _ _

@[simp]
theorem coef_smul (c : ℂ) (f : Wiener 𝔹 s) : coef (c • f) = c • coef f := by
  funext n; exact smul_comm _ c _

/-- The norm is the mass of weight `s` of the coefficients. -/
theorem enorm_eq_mass (f : Wiener 𝔹 s) : ‖f‖ₑ = mass s (coef f) := by
  have hn : ‖f‖ = ∑' n, ‖raw f n‖ := by
    have h := lp.norm_eq_tsum_rpow (p := 1) (by simp) (raw f)
    simpa using! h
  have hs : Summable fun n => ‖raw f n‖ := by
    simpa using! (lp.memℓp (raw f)).summable (by simp)
  rw [← ofReal_norm, hn, ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs, mass]
  refine tsum_congr fun n => ?_
  rw [coef, enorm_smul, ← mul_assoc, zpow_natCast, ← enorm_wtC, ← enorm_mul,
    mul_inv_cancel₀ (wtC_ne_zero s n), enorm_one, one_mul, ofReal_norm]

/-- The mass of the coefficients is finite. -/
theorem mass_coef_ne_top (f : Wiener 𝔹 s) : mass s (coef f) ≠ ⊤ := by
  rw [← enorm_eq_mass]
  exact enorm_ne_top

/-- The coefficients are absolutely summable. -/
theorem summable_norm_coef (f : Wiener 𝔹 s) : Summable fun n => ‖coef f n‖ :=
  summable_norm_of_mass_ne_top (Int.natCast_nonneg s) (mass_coef_ne_top f)

/-- A weighted family with finite mass gives an absolutely summable family. -/
theorem memℓp_wtC_smul {c : (Fin 4 → ℤ) → 𝔹} (h : mass s c ≠ ⊤) :
    Memℓp (fun n => wtC s n • c n) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one]
  refine tsum_enorm_ne_top_iff_summable_norm.1 (ne_of_eq_of_ne (tsum_congr fun n => ?_) h)
  rw [enorm_smul, enorm_wtC, zpow_natCast]

/-- The element with given coefficients of finite mass. -/
def mk (s : ℕ) (c : (Fin 4 → ℤ) → 𝔹) (h : mass s c ≠ ⊤) : Wiener 𝔹 s :=
  (⟨fun n => wtC s n • c n, memℓp_wtC_smul h⟩ : lp (fun _ : Fin 4 → ℤ => 𝔹) 1)

@[simp]
theorem coef_mk (c : (Fin 4 → ℤ) → 𝔹) (h : mass s c ≠ ⊤) : coef (mk s c h) = c := by
  funext n
  exact inv_smul_smul₀ (wtC_ne_zero s n) (c n)

/-- A bound on the mass bounds the norm. -/
theorem norm_le_of_mass_le {f : Wiener 𝔹 s} {C : ℝ} (hC : 0 ≤ C)
    (h : mass s (coef f) ≤ ENNReal.ofReal C) : ‖f‖ ≤ C := by
  rwa [← ENNReal.ofReal_le_ofReal_iff hC, ofReal_norm, enorm_eq_mass]

/-- The family of coefficients of the constant function one. -/
def oneCoef : (Fin 4 → ℤ) → 𝔹 :=
  fun n => if n = 0 then 1 else 0

/-- The mass of the coefficients of the constant one. -/
theorem mass_oneCoef : mass s (oneCoef (𝔹 := 𝔹)) = ‖(1 : 𝔹)‖ₑ := by
  rw [mass, tsum_eq_single 0 fun n hn => by simp [oneCoef, hn]]
  simp [oneCoef, wt]

/-- The mass of a convolution of two elements is at most the product of their norms. -/
theorem mass_conv_coef_le (f g : Wiener 𝔹 s) :
    mass s (conv (coef f) (coef g)) ≤ ‖f‖ₑ * ‖g‖ₑ := by
  rw [enorm_eq_mass, enorm_eq_mass]
  exact mass_conv_le (wt_pow_add_le s) _ _

instance : One (Wiener 𝔹 s) :=
  ⟨mk s oneCoef (by rw [mass_oneCoef]; exact enorm_ne_top)⟩

instance : Mul (Wiener 𝔹 s) :=
  ⟨fun f g => mk s (conv (coef f) (coef g))
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top) (mass_conv_coef_le f g))⟩

theorem coef_mul (f g : Wiener 𝔹 s) : coef (f * g) = conv (coef f) (coef g) :=
  coef_mk _ _

theorem coef_one : coef (1 : Wiener 𝔹 s) = oneCoef :=
  coef_mk _ _

/-- The value at the point `x` of the function with given coefficients. -/
def evalFun (x : Fin 4 → ℝ) (f : Wiener 𝔹 s) : 𝔹 :=
  series (coef f) x

theorem evalFun_add (x : Fin 4 → ℝ) (f g : Wiener 𝔹 s) :
    evalFun x (f + g) = evalFun x f + evalFun x g := by
  rw [evalFun, evalFun, evalFun, coef_add, series, series, series,
    ← ((summable_norm_smul_phase (summable_norm_coef f) x).of_norm).tsum_add
      (summable_norm_smul_phase (summable_norm_coef g) x).of_norm]
  exact tsum_congr fun n => smul_add _ _ _

theorem evalFun_mul (x : Fin 4 → ℝ) (f g : Wiener 𝔹 s) :
    evalFun x (f * g) = evalFun x f * evalFun x g := by
  rw [evalFun, coef_mul, series_conv (summable_norm_coef f) (summable_norm_coef g)]
  rfl

theorem evalFun_one (x : Fin 4 → ℝ) : evalFun x (1 : Wiener 𝔹 s) = 1 := by
  rw [evalFun, coef_one, series, tsum_eq_single 0 fun n hn => by simp [oneCoef, hn]]
  simp [oneCoef, FloerAnalysis.Beltrami.phase, FloerAnalysis.Beltrami.dot_apply]

/-- Elements with the same values are equal. -/
theorem evalFun_injective {f g : Wiener 𝔹 s} (h : ∀ x, evalFun x f = evalFun x g) : f = g :=
  Wiener.ext (congrFun (series_injective (summable_norm_coef f) (summable_norm_coef g) (funext h)))

theorem evalFun_zero (x : Fin 4 → ℝ) : evalFun x (0 : Wiener 𝔹 s) = 0 := by
  simp [evalFun, series]

instance : Ring (Wiener 𝔹 s) :=
  { (inferInstance : AddCommGroup (Wiener 𝔹 s)) with
    mul := (· * ·)
    one := 1
    left_distrib := fun a b c => evalFun_injective fun x => by
      simp only [evalFun_mul, evalFun_add, mul_add]
    right_distrib := fun a b c => evalFun_injective fun x => by
      simp only [evalFun_mul, evalFun_add, add_mul]
    zero_mul := fun a => evalFun_injective fun x => by
      simp only [evalFun_mul, evalFun_zero, zero_mul]
    mul_zero := fun a => evalFun_injective fun x => by
      simp only [evalFun_mul, evalFun_zero, mul_zero]
    mul_assoc := fun a b c => evalFun_injective fun x => by simp only [evalFun_mul, mul_assoc]
    one_mul := fun a => evalFun_injective fun x => by simp only [evalFun_mul, evalFun_one, one_mul]
    mul_one := fun a => evalFun_injective fun x => by simp only [evalFun_mul, evalFun_one, mul_one] }

instance : NormedRing (Wiener 𝔹 s) :=
  { (inferInstance : NormedAddCommGroup (Wiener 𝔹 s)), (inferInstance : Ring (Wiener 𝔹 s)) with
    norm_mul_le := fun f g => norm_le_of_mass_le (by positivity) <| by
      rw [coef_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      exact mass_conv_coef_le f g }

theorem evalFun_smul (x : Fin 4 → ℝ) (c : ℂ) (f : Wiener 𝔹 s) :
    evalFun x (c • f) = c • evalFun x f := by
  rw [evalFun, evalFun, coef_smul, series, series,
    ← ((summable_norm_smul_phase (summable_norm_coef f) x).of_norm).tsum_const_smul]
  exact tsum_congr fun n => smul_comm _ c _

instance : Algebra ℂ (Wiener 𝔹 s) :=
  Algebra.ofModule
    (fun c f g => evalFun_injective fun x => by simp only [evalFun_mul, evalFun_smul, smul_mul_assoc])
    (fun c f g => evalFun_injective fun x => by simp only [evalFun_mul, evalFun_smul, mul_smul_comm])

instance : NormedAlgebra ℂ (Wiener 𝔹 s) :=
  { (inferInstance : Algebra ℂ (Wiener 𝔹 s)) with
    norm_smul_le := fun c f => norm_smul_le c f }

/-- The value at a point is bounded by the norm. -/
theorem norm_evalFun_le (x : Fin 4 → ℝ) (f : Wiener 𝔹 s) : ‖evalFun x f‖ ≤ ‖f‖ := by
  have h : ∀ n, ‖coef f n‖ₑ ≤ ↑(wt n ^ (s : ℤ)) * ‖coef f n‖ₑ := fun n =>
    le_mul_of_one_le_left zero_le (by exact_mod_cast one_le_zpow₀ (one_le_wt n) (Int.natCast_nonneg s))
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg f), ofReal_norm, ofReal_norm, enorm_eq_mass]
  refine (enorm_tsum_le_tsum_enorm).trans (ENNReal.tsum_le_tsum fun n => ?_)
  rw [enorm_smul]
  refine le_trans (le_of_eq ?_) (h n)
  rw [← ofReal_norm, FloerAnalysis.Beltrami.norm_phase, ENNReal.ofReal_one, one_mul]

/-- Evaluation at a point as a continuous linear map. -/
def eval (x : Fin 4 → ℝ) : Wiener 𝔹 s →L[ℂ] 𝔹 :=
  LinearMap.mkContinuous
    { toFun := evalFun x, map_add' := evalFun_add x, map_smul' := evalFun_smul x } 1
    fun f => by simpa using! norm_evalFun_le x f

theorem eval_apply (x : Fin 4 → ℝ) (f : Wiener 𝔹 s) : eval x f = series (coef f) x :=
  rfl

theorem eval_mul (x : Fin 4 → ℝ) (f g : Wiener 𝔹 s) : eval x (f * g) = eval x f * eval x g :=
  evalFun_mul x f g

theorem eval_one (x : Fin 4 → ℝ) : eval x (1 : Wiener 𝔹 s) = 1 :=
  evalFun_one x

/-- Elements with the same values at all points are equal. -/
theorem eval_ext {f g : Wiener 𝔹 s} (h : ∀ x, eval x f = eval x g) : f = g :=
  evalFun_injective h

/-- Evaluation as a homomorphism of algebras. -/
def evalHom (x : Fin 4 → ℝ) : Wiener 𝔹 s →ₐ[ℂ] 𝔹 :=
  AlgHom.ofLinearMap (eval x).toLinearMap (eval_one x) (eval_mul x)

/-- Evaluation commutes with the exponential. -/
theorem eval_exp (x : Fin 4 → ℝ) (f : Wiener 𝔹 s) :
    eval x (NormedSpace.exp f) = NormedSpace.exp (eval x f) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (evalHom x) (eval x).continuous f
    (by simp [NormedSpace.expSeries_radius_eq_top])

/-- Multiplication of the coefficients by a scalar family of order `s - s'`. -/
def multiplier (σ : (Fin 4 → ℤ) → ℂ) (C : ℝ≥0)
    (hσ : ∀ n, wt n ^ (s' : ℤ) * ‖σ n‖₊ ≤ C * wt n ^ (s : ℤ)) : Wiener 𝔹 s →L[ℂ] Wiener 𝔹 s' :=
  LinearMap.mkContinuous
    { toFun := fun f => mk s' (fun n => σ n • coef f n)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (mass_coef_ne_top f))
          (mass_smul_le hσ _))
      map_add' := fun f g => Wiener.ext fun n => by
        simp only [coef_mk, coef_add, Pi.add_apply, smul_add]
      map_smul' := fun c f => Wiener.ext fun n => by
        simp only [coef_mk, coef_smul, Pi.smul_apply, RingHom.id_apply, smul_comm (σ n) c] }
    C fun f => norm_le_of_mass_le (by positivity) <| by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coef_mk]
      rw [ ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal, ofReal_norm,
        enorm_eq_mass]
      exact mass_smul_le hσ _

@[simp]
theorem coef_multiplier (σ : (Fin 4 → ℤ) → ℂ) (C : ℝ≥0)
    (hσ : ∀ n, wt n ^ (s' : ℤ) * ‖σ n‖₊ ≤ C * wt n ^ (s : ℤ)) (f : Wiener 𝔹 s) :
    coef (multiplier σ C hσ f) = fun n => σ n • coef f n := by
  simp only [multiplier, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, coef_mk]

end Wiener

end Gauge.Uhlenbeck
