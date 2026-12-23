import Canon.Lemmas.CobordismLow.Generic.JetAlgebra
import Canon.Published2.JetGradient

/-!
# Jets of two variables by coefficients and by polynomials

The `K`-jets of functions of two variables are the families of coefficients of degree at most `K`,
and they are the polynomials modulo the terms of degree above `K`.  Under the correspondence of
the two descriptions the span of the truncated multiples of the partial derivatives is the gradient
ideal.

## Main definitions

* `Published2.Links.JetGradient.series c`: the power series in two variables with coefficients `c`.
* `Published2.Links.JetGradient.jetEquiv K`: the coefficients of a polynomial modulo the terms of
  degree above `K`.

## Main results

* `Published2.Links.JetGradient.map_gradientIdeal`: the gradient ideal is `gradientSpan`.
-/

open CobordismLow MvPowerSeries Published2.JetGradient

noncomputable section

namespace Published2.Links.JetGradient

/-- The exponent of the monomial `x^i y^j`. -/
def exponent (q : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 q.1 + Finsupp.single 1 q.2

/-- The exponent of the first variable. -/
@[simp]
theorem exponent_zero (q : ℕ × ℕ) : exponent q 0 = q.1 := by
  simp [exponent]

/-- The exponent of the second variable. -/
@[simp]
theorem exponent_one (q : ℕ × ℕ) : exponent q 1 = q.2 := by
  simp [exponent]

/-- Every exponent comes from a pair. -/
theorem exponent_mk (a : Fin 2 →₀ ℕ) : exponent (a 0, a 1) = a := by
  ext i
  fin_cases i <;> simp

/-- The degree of a monomial in two variables. -/
theorem degree_eq (a : Fin 2 →₀ ℕ) : a.degree = a 0 + a 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

/-- One exponent is at most another when this holds for both variables. -/
theorem exponent_le {p q : ℕ × ℕ} : exponent p ≤ exponent q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  rw [Finsupp.le_def, Fin.forall_fin_two]
  simp

/-- The power series with given coefficients. -/
def series (c : ℕ × ℕ → ℝ) : MvPowerSeries (Fin 2) ℝ := fun a => c (a 0, a 1)

/-- The coefficients of the power series. -/
theorem coeff_series (c : ℕ × ℕ → ℝ) (a : Fin 2 →₀ ℕ) : coeff a (series c) = c (a 0, a 1) := rfl

/-- Every power series in two variables is given by its coefficients. -/
theorem series_coeff (f : MvPowerSeries (Fin 2) ℝ) :
    series (fun q => coeff (exponent q) f) = f := by
  ext a
  rw [coeff_series, exponent_mk]

/-- The coefficients of degree at most `K` of a polynomial. -/
def polyCoeffs (K : ℕ) : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (JetIndex K) :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
    LinearMap.pi fun β => MvPolynomial.lcoeff ℝ (exponent β.exponents)

/-- The coefficients are those of the polynomial. -/
theorem polyCoeffs_apply (K : ℕ) (p : MvPolynomial (Fin 2) ℝ) (β : JetIndex K) :
    polyCoeffs K p β = p.coeff (exponent β.exponents) := rfl

/-- The polynomials without terms of degree at most `K`. -/
theorem ker_polyCoeffs (K : ℕ) : LinearMap.ker (polyCoeffs K) =
    (MvPolynomial.idealOfVars (Fin 2) ℝ ^ (K + 1)).restrictScalars ℝ := by
  ext p
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro h a ha
    rw [degree_eq] at ha
    have := congrArg (fun v => v (JetIndex.mk (a 0) (a 1) (by omega))) h
    simpa [polyCoeffs_apply, exponent_mk] using this
  · intro h
    ext β
    exact h _ (by rw [degree_eq, exponent_zero, exponent_one]; exact Nat.lt_succ_of_le β.2)

/-- Every family of coefficients is that of a polynomial. -/
theorem polyCoeffs_surjective (K : ℕ) : Function.Surjective (polyCoeffs K) := by
  intro v
  refine ⟨∑ β, MvPolynomial.monomial (exponent β.exponents) (v β), ?_⟩
  ext γ
  rw [polyCoeffs_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single γ]
  · simp
  · intro β _ hβ
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    refine hβ (JetIndex.exponents_injective (Prod.ext ?_ ?_))
    · simpa using DFunLike.congr_fun h 0
    · simpa using DFunLike.congr_fun h 1
  · simp

/-- A polynomial modulo the terms of degree above `K` is given by its coefficients of degree at
most `K`. -/
def jetEquiv (K : ℕ) :
    (MvPolynomial (Fin 2) ℝ ⧸ MvPolynomial.idealOfVars (Fin 2) ℝ ^ (K + 1)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (JetIndex K) :=
  (Submodule.Quotient.restrictScalarsEquiv ℝ
      (MvPolynomial.idealOfVars (Fin 2) ℝ ^ (K + 1))).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_polyCoeffs K).symm ≪≫ₗ
    (polyCoeffs K).quotKerEquivOfSurjective (polyCoeffs_surjective K)

/-- The jet of a power series has its coefficients. -/
theorem jetEquiv_truncTotalAlgHom (K : ℕ) (f : MvPowerSeries (Fin 2) ℝ) (β : JetIndex K) :
    jetEquiv K (truncTotalAlgHom (Fin 2) ℝ (K + 1) f) β = coeff (exponent β.exponents) f := by
  refine (polyCoeffs_apply K (truncTotal (K + 1) f) β).trans (coeff_truncTotal f ?_)
  rw [degree_eq, exponent_zero, exponent_one]
  exact Nat.lt_succ_of_le β.2

/-- The jet of the product of a monomial with a partial derivative. -/
theorem jetEquiv_monomial_mul (K : ℕ) (c : ℕ × ℕ → ℝ) (b : Bool) (α : JetIndex K) (x : ℝ) :
    jetEquiv K (truncTotalAlgHom (Fin 2) ℝ (K + 1)
        (monomial (exponent α.exponents) x * pderiv ℝ (finTwoEquiv.symm b) (series c))) =
      x • jetColumn K c (b, α) := by
  ext β
  rw [jetEquiv_truncTotalAlgHom, PiLp.smul_apply, jetColumn_apply, coeff_monomial_mul, smul_ite,
    smul_zero]
  simp only [exponent_le]
  refine if_congr Iff.rfl ?_ rfl
  rw [coeff_pderiv, coeff_series]
  cases b
  · simp [gradCoeff, mul_comm, show finTwoEquiv.symm false = 0 from rfl]
  · simp [gradCoeff, mul_comm, show finTwoEquiv.symm true = 1 from rfl]

/-- The product of any monomial with a partial derivative lies in the span. -/
theorem jetEquiv_mem_gradientSpan (K : ℕ) (c : ℕ × ℕ → ℝ) (a : Fin 2 →₀ ℕ) (x : ℝ) (i : Fin 2) :
    jetEquiv K (truncTotalAlgHom (Fin 2) ℝ (K + 1) (monomial a x * pderiv ℝ i (series c))) ∈
      gradientSpan K c := by
  by_cases ha : a 0 + a 1 ≤ K
  · have h := jetEquiv_monomial_mul K c (finTwoEquiv i) (JetIndex.mk (a 0) (a 1) ha) x
    rw [JetIndex.exponents_mk, exponent_mk, Equiv.symm_apply_apply] at h
    rw [h]
    exact Submodule.smul_mem _ x (Submodule.subset_span ⟨_, rfl⟩)
  · convert Submodule.zero_mem _
    ext β
    rw [jetEquiv_truncTotalAlgHom, coeff_monomial_mul, if_neg]
    · rfl
    · intro hle
      have h0 := hle 0
      have h1 := hle 1
      have := β.2
      rw [exponent_zero] at h0
      rw [exponent_one] at h1
      simp only [JetIndex.exponents] at h0 h1
      omega

/-- The gradient ideal in the space of `K`-jets is the span of the truncated multiples of the
partial derivatives. -/
theorem map_gradientIdeal (K : ℕ) (c : ℕ × ℕ → ℝ) :
    ((gradientIdeal K (series c)).restrictScalars ℝ).map (jetEquiv K).toLinearMap =
      gradientSpan K c := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [Submodule.map_le_iff_le_comap]
    intro z hz
    rw [Submodule.restrictScalars_mem, gradientIdeal, jacobianIdeal, Ideal.map_span,
      ← Set.range_comp] at hz
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hz
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (r i)
    rw [← hp]
    clear hp hz
    induction p using MvPolynomial.induction_on' with
    | monomial a x =>
      have h := map_smul (truncTotalAlgHom (Fin 2) ℝ (K + 1)) (MvPolynomial.monomial a x)
        (pderiv ℝ i (series c))
      have hx := jetEquiv_mem_gradientSpan K c a x i
      rw [← MvPolynomial.coe_monomial] at hx
      exact (congrArg (fun q => jetEquiv K q ∈ gradientSpan K c) h).mp hx
    | add p q hp hq =>
      rw [map_add, add_smul]
      exact Submodule.add_mem _ hp hq
  · rintro _ ⟨⟨b, α⟩, rfl⟩
    exact ⟨_, Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)),
      (jetEquiv_monomial_mul K c b α 1).trans (one_smul _ _)⟩

end Published2.Links.JetGradient

end
