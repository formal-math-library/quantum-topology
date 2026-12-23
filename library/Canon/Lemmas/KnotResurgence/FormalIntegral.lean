/-
The perturbative series of a Neumann–Zagier datum is a quotient of Gaussian integrals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.PolynomialWick
import Canon.Lemmas.KnotResurgence.ConjugateSeries
import Canon.Lemmas.KnotResurgence.GaussianExpansion
import Canon.Lemmas.KnotResurgence.Hessian
import Canon.Lemmas.Plumbing.GaussianIntegral
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed

/-!
# The perturbative series is a quotient of Gaussian integrals

Dimofte and Garoufalidis define their series as the quotient of the integrals of
`exp (-½ xᵀHx) f(x)` and `exp (-½ xᵀHx)`, where `H = -B⁻¹ A + diag (1 / (1 - z))` and `f` is a
series in `ħ^(1/2)` with polynomial coefficients.  The symmetric matrix `H` is complex, so that the
integrals converge over a suitable real subspace `x = S y` only: one on which the real part of
`xᵀHx` is positive definite.  There they are those of the contraction of pairs of variables by
`H⁻¹`.

## Main results

* `NeumannZagierDatum.FormalIntegral.average_eq_gaussianAverage`: Wick's theorem for a complex
  symmetric matrix.
* `NeumannZagierDatum.coeff_perturbativeSeries_eq_average`: the perturbative series is the quotient
  of the integrals, over every such subspace.
-/

open MeasureTheory Matrix MvPolynomial Published3.Links.FormalGaussian

noncomputable section

namespace NeumannZagierDatum.FormalIntegral

variable {ι : Type*} [Fintype ι]

/-- Wick's recursion determines a functional on polynomials. -/
theorem eq_gaussianAverage {P : Matrix ι ι ℂ} (hP : P.IsSymm) (φ : MvPolynomial ι ℂ →ₗ[ℂ] ℂ)
    (h1 : φ 1 = 1) (hX : ∀ a p, φ (X a * p) = ∑ b, P a b * φ (pderiv b p))
    (p : MvPolynomial ι ℂ) : φ p = gaussianAverage P p := by
  let ψ : MvPolynomial ι ℂ →ₗ[ℂ] ℂ :=
    { toFun := gaussianAverage P
      map_add' := gaussianAverage_add P
      map_smul' := gaussianAverage_smul P }
  have hψ : ∀ a p, ψ (X a * p) = ∑ b, P a b * ψ (pderiv b p) := fun a p =>
    (gaussianAverage_X_mul P hP a p).trans ((map_sum ψ _ _).trans
      (by simp only [map_smul, smul_eq_mul]))
  have key : ∀ (n : ℕ) (d : ι →₀ ℕ), d.degree = n → φ (monomial d 1) = ψ (monomial d 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd
      by_cases h0 : d = 0
      · have h2 : gaussianAverage P 1 = 1 := by
          rw [gaussianAverage_eq_sum P (N := 1) (by simp)]
          simp
        rw [h0, monomial_zero', C_1, h1]
        exact h2.symm
      · obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp h0
        obtain ⟨e, rfl⟩ : ∃ e, d = Finsupp.single a 1 + e := ⟨d - Finsupp.single a 1,
          (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ha))).symm⟩
        rw [map_add, Finsupp.degree_single] at hd
        rw [show monomial (Finsupp.single a 1 + e) (1 : ℂ) = X a * monomial e 1 by
          rw [X, monomial_mul, one_mul], hX, hψ]
        refine Finset.sum_congr rfl fun b _ => congrArg _ ?_
        have h3 := Finsupp.degree_mono (tsub_le_self (a := e) (b := Finsupp.single b 1))
        rw [pderiv_monomial, one_mul, ← mul_one (e b : ℂ), ← smul_eq_mul, ← smul_monomial,
          map_smul, map_smul, ih _ (by omega) _ rfl]
  suffices h : φ = ψ from DFunLike.congr_fun h p
  exact linearMap_ext fun d => LinearMap.ext_ring (key _ d rfl)

variable (H S : Matrix ι ι ℂ)

/-- The point `S y` of the real span of the columns of `S`. -/
def point (y : ι → ℝ) : ι → ℂ := S *ᵥ fun i => (y i : ℂ)

/-- The Gaussian weight `exp (-½ xᵀHx)` at the point `x = S y`. -/
def weight (y : ι → ℝ) : ℂ := Complex.exp (-(point S y ⬝ᵥ H *ᵥ point S y) / 2)

/-- The real and the imaginary part of the exponent. -/
theorem weight_eq (y : ι → ℝ) : weight H S y =
    Complex.exp (-(y ⬝ᵥ (Sᵀ * H * S).map Complex.re *ᵥ y : ℝ) / 2 -
      Complex.I * (y ⬝ᵥ (Sᵀ * H * S).map Complex.im *ᵥ y : ℝ) / 2) := by
  have h : point S y ⬝ᵥ H *ᵥ point S y =
      (fun i => (y i : ℂ)) ⬝ᵥ (Sᵀ * H * S) *ᵥ fun i => (y i : ℂ) := by
    rw [point, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ Sᵀ, vecMul_transpose]
  have h2 : (fun i => (y i : ℂ)) ⬝ᵥ (Sᵀ * H * S) *ᵥ (fun i => (y i : ℂ)) =
      (y ⬝ᵥ (Sᵀ * H * S).map Complex.re *ᵥ y : ℝ) +
        Complex.I * (y ⬝ᵥ (Sᵀ * H * S).map Complex.im *ᵥ y : ℝ) := by
    simp only [dotProduct, mulVec, map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im ((Sᵀ * H * S) i j)]
    ring
  rw [weight, h, h2]
  congr 1
  ring

/-- The point depends continuously on `y`. -/
theorem continuous_point : Continuous (point S) := by
  unfold point
  fun_prop

/-- The weight is continuous. -/
theorem continuous_weight : Continuous (weight H S) := by
  unfold weight point
  fun_prop

variable [DecidableEq ι]

variable {H S} in
/-- Polynomials are integrable against the weight. -/
theorem integrable_eval_mul_weight (hS : ((Sᵀ * H * S).map Complex.re).PosDef)
    (p : MvPolynomial ι ℂ) : Integrable fun y => p.eval (point S y) * weight H S y := by
  obtain ⟨a, ha, h⟩ := Plumbing.exists_pos_mul_sum_sq_le hS
  have hq (y : ι → ℝ) : Supplements.PolynomialWick.value
      (bind₁ (fun i => ∑ j, C (S i j) * X j) p) y = p.eval (point S y) := by
    rw [Supplements.PolynomialWick.value, ← coe_aeval_eq_eval, RingHom.coe_coe, aeval_bind₁,
      ← coe_aeval_eq_eval, RingHom.coe_coe]
    simp only [map_sum, map_mul, aeval_C, aeval_X]
    rfl
  refine (Supplements.PolynomialWick.integrable_value_mul_weight 0 1 (half_pos ha)
    (bind₁ (fun i => ∑ j, C (S i j) * X j) p)).mono
    (((MvPolynomial.continuous_eval p).comp (continuous_point S)).mul
      (continuous_weight H S)).aestronglyMeasurable (.of_forall fun y => ?_)
  rw [norm_mul, norm_mul, hq, Supplements.PolynomialWick.norm_weight, weight_eq,
    Complex.norm_exp, ← Real.exp_sum, ← Finset.mul_sum]
  gcongr
  have h2 := h y
  simp
  linarith

/-- The derivative of the point along a coordinate of `y`. -/
theorem hasDerivAt_point (b i : ι) (y : ι → ℝ) :
    HasDerivAt (fun t : ℝ => point S (y + t • Pi.single b 1) i) (S i b) 0 := by
  have h : (fun t : ℝ => point S (y + t • Pi.single b 1) i) = fun t : ℝ =>
      point S y i + S i b * t := by
    ext t
    rw [point, show (fun i => ((y + t • Pi.single b 1 : ι → ℝ) i : ℂ)) =
      (fun i => (y i : ℂ)) + (t : ℂ) • Pi.single b 1 by
        ext j
        by_cases hj : j = b <;> simp [hj], mulVec_add, mulVec_smul]
    simp [point, mul_comm]
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (S i b)).const_add (point S y i)

/-- The derivative of a polynomial along a coordinate of `y`. -/
theorem hasLineDerivAt_eval (p : MvPolynomial ι ℂ) (b : ι) (y : ι → ℝ) :
    HasLineDerivAt ℝ (fun y => p.eval (point S y))
      (∑ d, S d b * (pderiv d p).eval (point S y)) y (Pi.single b 1) := by
  have key : HasDerivAt (fun t : ℝ => p.eval (point S (y + t • Pi.single b 1)))
      (∑ d, S d b * (pderiv d p).eval (point S y)) 0 := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa using hasDerivAt_const (0 : ℝ) a
    | add p r hp hr => simpa only [map_add, mul_add, Finset.sum_add_distrib] using hp.fun_add hr
    | mul_X p i hp =>
      have h := hp.fun_mul (hasDerivAt_point S b i y)
      simp only [map_mul, eval_X]
      refine h.congr_deriv ?_
      simp only [zero_smul, add_zero, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul,
        eval_X, Pi.single_apply, apply_ite, map_one, map_zero, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul]
      simp [mul_comm, mul_left_comm, add_comm]
  exact key

variable {H} in
/-- The derivative of the weight along a coordinate of `y`. -/
theorem hasLineDerivAt_weight (hH : H.IsSymm) (b : ι) (y : ι → ℝ) :
    HasLineDerivAt ℝ (weight H S)
      (-(∑ d, S d b * (H *ᵥ point S y) d) * weight H S y) y (Pi.single b 1) := by
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_point S b i y).fun_mul
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasDerivAt_point S b j y).const_mul (H i j))
  have h2 := (h1.fun_neg.div_const 2).cexp
  refine HasDerivAt.congr_deriv h2 ?_
  have h3 : ∑ i, point S y i * ∑ j, H i j * S j b = ∑ i, S i b * ∑ j, H i j * point S y j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hH.apply]
    ring
  simp only [zero_smul, add_zero, Finset.sum_add_distrib, h3]
  rw [mul_comm, weight]
  congr 1
  simp only [mulVec, dotProduct]
  ring

variable {H S} in
/-- Integration by parts against the weight. -/
theorem sum_mul_integral_pderiv (hH : H.IsSymm) (hS : ((Sᵀ * H * S).map Complex.re).PosDef)
    (p : MvPolynomial ι ℂ) (b : ι) :
    ∑ d, S d b * ∫ y, (pderiv d p).eval (point S y) * weight H S y =
      ∑ d, S d b * ∑ c, H d c * ∫ y, (X c * p).eval (point S y) * weight H S y := by
  have hi := integrable_eval_mul_weight hS
  have h1 (y : ι → ℝ) : p.eval (point S y) *
      (-(∑ d, S d b * (H *ᵥ point S y) d) * weight H S y) =
        -∑ d, S d b * ∑ c, H d c * ((X c * p).eval (point S y) * weight H S y) := by
    simp only [mulVec, dotProduct, map_mul, eval_X, Finset.mul_sum, Finset.sum_mul, neg_mul,
      mul_neg]
    congr 1
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have h2 (y : ι → ℝ) : (∑ d, S d b * (pderiv d p).eval (point S y)) * weight H S y =
      ∑ d, S d b * ((pderiv d p).eval (point S y) * weight H S y) := by
    simp only [Finset.sum_mul, mul_assoc]
  have h3 (c d : ι) := (hi (X c * p)).const_mul (H d c)
  have h4 (d : ι) := (integrable_finsetSum Finset.univ fun c _ => h3 c d).const_mul (S d b)
  have h5 (d : ι) := (hi (pderiv d p)).const_mul (S d b)
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (ι → ℝ))) (B := ContinuousLinearMap.mul ℝ ℂ)
    ((integrable_finsetSum Finset.univ fun d _ => h5 d).congr (.of_forall fun y => (h2 y).symm))
    ((integrable_finsetSum Finset.univ fun d _ => h4 d).neg.congr (.of_forall fun y => (h1 y).symm))
    (hi p) (fun y _ => hasLineDerivAt_eval S p b y) fun y _ => hasLineDerivAt_weight S hH b y
  simp only [ContinuousLinearMap.mul_apply', h1, h2, integral_neg, neg_inj] at h
  rw [integral_finsetSum _ fun d _ => h4 d, integral_finsetSum _ fun d _ => h5 d] at h
  simp only [integral_const_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_finsetSum _ fun c _ => h3 c d]
  simp only [integral_const_mul]

/-- A symmetric matrix with positive definite real part is invertible. -/
theorem det_ne_zero_of_posDef {K : Matrix ι ι ℂ} (hK : K.IsSymm)
    (h : (K.map Complex.re).PosDef) : K.det ≠ 0 := by
  obtain ⟨c, hc, hR⟩ := Plumbing.exists_pos_mul_sum_sq_le h
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv, h0⟩
  set a : ι → ℝ := fun i => (v i).re
  set b : ι → ℝ := fun i => (v i).im
  have h1 : K.map Complex.re *ᵥ a = K.map Complex.im *ᵥ b := by
    ext i
    have h2 := congrArg Complex.re (congrFun h0 i)
    simp only [mulVec, dotProduct, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib,
      Pi.zero_apply, Complex.zero_re] at h2
    exact sub_eq_zero.1 h2
  have h2 : K.map Complex.re *ᵥ b = -(K.map Complex.im *ᵥ a) := by
    ext i
    have h3 := congrArg Complex.im (congrFun h0 i)
    simp only [mulVec, dotProduct, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib,
      Pi.zero_apply, Complex.zero_im] at h3
    exact eq_neg_of_add_eq_zero_left h3
  have h3 : b ⬝ᵥ K.map Complex.im *ᵥ a = a ⬝ᵥ K.map Complex.im *ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hK.map Complex.im).eq, dotProduct_comm]
  have h4 := hR a
  have h5 := hR b
  rw [h1] at h4
  rw [h2, dotProduct_neg, h3] at h5
  have h6 : ∑ i, Complex.normSq (v i) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
    simp only [Complex.normSq_apply, ← sq, Finset.sum_add_distrib]
    nlinarith
  exact hv (funext fun i => Complex.normSq_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).1 h6 i
      (Finset.mem_univ i)))

variable {H S} in
/-- The Gaussian integral is not zero. -/
theorem integral_weight_ne_zero (hH : H.IsSymm) (hS : ((Sᵀ * H * S).map Complex.re).PosDef) :
    ∫ y, weight H S y ≠ 0 := by
  obtain ⟨B, hB, hR⟩ := Plumbing.exists_eq_transpose_mul_self hS
  have hw := weight_eq H S
  have hK : (Sᵀ * H * S).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hH.eq, Matrix.mul_assoc]
  have hc := continuous_weight H S
  set w := weight H S
  set K := Sᵀ * H * S
  set Q := -(B⁻¹ᵀ * K.map Complex.im * B⁻¹) with hQ'
  have hQ : Q.IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_neg, transpose_mul, transpose_mul,
      transpose_transpose, (hK.map Complex.im).eq, ← Matrix.mul_assoc]
  have h1 (u : ι → ℝ) : w (B⁻¹ *ᵥ u) = Complex.exp
      (Complex.I / (2 * (1 : ℝ)) * (u ⬝ᵥ Q *ᵥ u : ℝ) - ((1 / 2 : ℝ) : ℂ) * (u ⬝ᵥ u : ℝ)) := by
    have h2 : (B⁻¹ *ᵥ u) ⬝ᵥ (Bᵀ * B) *ᵥ B⁻¹ *ᵥ u = u ⬝ᵥ u := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
        mul_nonsing_inv _ hB, one_mulVec]
    have h3 : u ⬝ᵥ Q *ᵥ u = -((B⁻¹ *ᵥ u) ⬝ᵥ K.map Complex.im *ᵥ B⁻¹ *ᵥ u) := by
      rw [hQ', neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u,
        vecMul_transpose]
    rw [hw, hR, h2, h3]
    congr 1
    push_cast
    ring
  have h2 := BVBFV.integral_exp_quadratic_damped hQ 1 one_half_pos
  simp only [← h1] at h2
  intro h0
  have h3 := integral_map (μ := (volume : Measure (ι → ℝ))) (φ := fun u => B⁻¹ *ᵥ u)
    (by fun_prop) hc.aestronglyMeasurable
  have h4 : Measure.map (fun u => B⁻¹ *ᵥ u) volume =
      ENNReal.ofReal |(B⁻¹.det)⁻¹| • (volume : Measure (ι → ℝ)) :=
    Real.map_matrix_volume_pi_eq_smul_volume_pi (isUnit_nonsing_inv_det B hB).ne_zero
  rw [h4, integral_smul_measure, h0, smul_zero, h2, eq_comm, Finset.prod_eq_zero_iff] at h3
  obtain ⟨i, -, h5⟩ := h3
  rw [Complex.cpow_eq_zero_iff, div_eq_zero_iff] at h5
  refine h5.1.elim (by simp [Real.pi_ne_zero]) fun h6 => ?_
  simpa [Complex.div_re] using congrArg Complex.re h6

/-- The quotient `⟨p⟩` of the integrals of `exp (-½ xᵀHx) p(x)` and `exp (-½ xᵀHx)` over the real
span of the columns of `S`. -/
def average (p : MvPolynomial ι ℂ) : ℂ :=
  (∫ y, p.eval (point S y) * weight H S y) / ∫ y, weight H S y

variable {H S}

/-- **Wick's theorem**: the quotient contracts the variables in pairs by `H⁻¹`. -/
theorem average_eq_gaussianAverage (hH : H.IsSymm) (hS : ((Sᵀ * H * S).map Complex.re).PosDef)
    (p : MvPolynomial ι ℂ) : average H S p = gaussianAverage H⁻¹ p := by
  have hi := integrable_eval_mul_weight hS
  have h0 := integral_weight_ne_zero hH hS
  have hdet := det_ne_zero_of_posDef (K := Sᵀ * H * S)
    (by rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hH.eq, Matrix.mul_assoc]) hS
  rw [det_mul, det_mul, det_transpose] at hdet
  let φ : MvPolynomial ι ℂ →ₗ[ℂ] ℂ :=
    { toFun := average H S
      map_add' := fun p q => by
        simp only [average, map_add, add_mul]
        rw [integral_add (hi p) (hi q), add_div]
      map_smul' := fun c p => by
        simp only [average, smul_eval, mul_assoc, integral_const_mul, mul_div_assoc, smul_eq_mul,
          RingHom.id_apply] }
  refine eq_gaussianAverage hH.inv φ ?_ (fun a p => ?_) p
  · change average H S 1 = 1
    simp [average, h0]
  · set u : ι → ℂ := fun d => ∫ y, (pderiv d p).eval (point S y) * weight H S y
    set v : ι → ℂ := fun c => ∫ y, (X c * p).eval (point S y) * weight H S y with hv
    have h1 : Sᵀ *ᵥ u = Sᵀ *ᵥ H *ᵥ v := funext fun b => sum_mul_integral_pderiv hH hS p b
    have h2 : u = H *ᵥ v := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by
      rw [det_transpose]
      exact (right_ne_zero_of_mul hdet).isUnit)) h1
    have h3 : v = H⁻¹ *ᵥ u := by
      rw [h2, mulVec_mulVec, nonsing_inv_mul _ (right_ne_zero_of_mul
        (left_ne_zero_of_mul hdet)).isUnit, one_mulVec]
    change v a / _ = ∑ b, H⁻¹ a b * (u b / _)
    rw [h3]
    simp only [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

omit [DecidableEq ι] in
/-- Odd polynomials average to zero. -/
theorem average_eq_zero {p : MvPolynomial ι ℂ} (hp : ∀ x, p.eval (-x) = -p.eval x) :
    average H S p = 0 := by
  have hn (y : ι → ℝ) : point S (-y) = -point S y := by
    rw [point, point, ← mulVec_neg]
    congr 1
    ext i
    simp
  have h := integral_neg_eq_self (fun y => p.eval (point S y) * weight H S y) volume
  simp only [hn, hp, weight, mulVec_neg, neg_dotProduct_neg, neg_mul, integral_neg] at h
  rw [average, div_eq_zero_iff]
  exact Or.inl (self_eq_neg.1 h.symm)

/-- An invertible symmetric matrix is the identity in suitable coordinates. -/
theorem exists_transpose_mul_mul_eq_one (hH : H.IsSymm) (hdet : H.det ≠ 0) :
    ∃ S : Matrix ι ι ℂ, Sᵀ * H * S = 1 := by
  have h (M : Matrix ι ι ℂ) (hM : M.IsSymm) :
      M.toQuadraticForm'.associated = Matrix.toLinearMap₂' ℂ M :=
    QuadraticMap.associated_left_inverse ℂ fun x y => by
      rw [toLinearMap₂'_apply', toLinearMap₂'_apply', dotProduct_mulVec, ← mulVec_transpose, hM.eq,
        dotProduct_comm]
  have hs (M : Matrix ι ι ℂ) (hM : M.IsSymm) (hd : M.det ≠ 0) :
      M.toQuadraticForm'.associated.SeparatingLeft := by
    rw [h M hM, separatingLeft_toLinearMap₂'_iff]
    exact (nondegenerate_of_det_ne_zero hd).1
  obtain ⟨e⟩ := QuadraticForm.equivalent_of_isAlgClosed _ _ (hs 1 isSymm_one (by simp))
    (hs H hH hdet)
  have h2 : H.toQuadraticForm'.comp e.toLinearEquiv.toLinearMap =
      (1 : Matrix ι ι ℂ).toQuadraticForm' := QuadraticMap.ext fun x => e.map_app x
  have h3 := congrArg QuadraticForm.toMatrix' h2
  rw [QuadraticForm.toMatrix'_comp, QuadraticForm.toMatrix', QuadraticForm.toMatrix', h H hH,
    h 1 isSymm_one, LinearMap.toMatrix'_toLinearMap₂', LinearMap.toMatrix'_toLinearMap₂'] at h3
  exact ⟨_, h3⟩

end FormalIntegral

open FormalIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- The coefficient of `ħ^(m/2)` of the integrand has the parity of `m`. -/
theorem eval_neg_coeff_exp (m : ℕ) (x : ι → ℂ) :
    (PowerSeries.coeff m ((PowerSeries.exp ℚ).subst D.exponentSeries)).eval (-x) =
      (-1) ^ m * (PowerSeries.coeff m ((PowerSeries.exp ℚ).subst D.exponentSeries)).eval x := by
  have h1 : PowerSeries.map (eval (-x)) D.exponentSeries =
      PowerSeries.rescale (-1) (PowerSeries.map (eval x) D.exponentSeries) := by
    refine PowerSeries.ext fun k => ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_map, exponentSeries,
      PowerSeries.coeff_mk]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    rw [if_neg hk]
    simp only [map_add, mul_add, map_sum, map_mul, eval_C, map_pow, map_neg, eval_X, Finset.mul_sum,
      Pi.neg_apply, neg_neg]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n hn => ?_
      have h2 : (-1 : ℂ) ^ k = (-1) ^ (k + 2 - 2 * n) := neg_one_pow_congr (by
        have := Finset.mem_range.1 hn
        rw [Nat.even_iff, Nat.even_iff]
        omega)
      rw [h2, mul_left_comm, ← mul_pow, neg_one_mul, neg_neg]
    · split_ifs with h
      · simp [h]
      · simp
    · split_ifs with h
      · simp [h]
      · simp
  have h2 (j : ℕ) : (PowerSeries.coeff m (D.exponentSeries ^ j)).eval (-x) =
      (-1) ^ m * (PowerSeries.coeff m (D.exponentSeries ^ j)).eval x := by
    rw [← PowerSeries.coeff_map, map_pow, h1, ← map_pow, ← map_pow, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map]
  rw [ConjugateSeries.coeff_exp_subst _ (ConjugateSeries.constantCoeff_exponentSeries D)]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_rat_smul, map_rat_smul, h2, mul_smul_comm]

/-- **The perturbative series is the quotient of the integrals** of `exp (-½ xᵀHx) f(x)` and
`exp (-½ xᵀHx)`, over every real subspace `x = S y` on which the real part of `xᵀHx` is positive
definite: the coefficient of `ħᵏ` in `f` averages to that of the series, and those of the other
powers of `ħ^(1/2)` average to zero.  If `det B` and the one-loop invariant are not zero, there are
such subspaces. -/
theorem coeff_perturbativeSeries_eq_average (hB : D.B.det ≠ 0) (hτ : D.oneLoop ≠ 0) :
    (∃ S : Matrix ι ι ℂ, ((Sᵀ * D.hessian D.z * S).map Complex.re).PosDef) ∧
      ∀ S : Matrix ι ι ℂ, ((Sᵀ * D.hessian D.z * S).map Complex.re).PosDef → ∀ k : ℕ,
        PowerSeries.coeff k D.perturbativeSeries = average (D.hessian D.z) S
          (PowerSeries.coeff (2 * k) ((PowerSeries.exp ℚ).subst D.exponentSeries)) ∧
        average (D.hessian D.z) S
          (PowerSeries.coeff (2 * k + 1) ((PowerSeries.exp ℚ).subst D.exponentSeries)) = 0 := by
  have hH : (D.hessian D.z).IsSymm := by
    rw [IsSymm, hessian, transpose_add, transpose_neg,
      ConjectureProofs.Resurgence.quadraticMatrix_transpose D hB, diagonal_transpose]
  refine ⟨?_, fun S hS k => ⟨?_, average_eq_zero fun x => ?_⟩⟩
  · obtain ⟨S, hS⟩ := exists_transpose_mul_mul_eq_one hH
      ((det_hessian_eq_zero_iff D hB).not.2 hτ)
    refine ⟨S, ?_⟩
    rw [hS, Matrix.map_one _ Complex.zero_re Complex.one_re]
    exact PosDef.one
  · rw [average_eq_gaussianAverage hH hS, perturbativeSeries, PowerSeries.coeff_mk]
    rfl
  · rw [eval_neg_coeff_exp, pow_succ, pow_mul]
    simp

end NeumannZagierDatum
