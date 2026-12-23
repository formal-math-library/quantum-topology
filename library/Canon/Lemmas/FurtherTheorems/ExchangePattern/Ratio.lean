import Canon.Lemmas.FurtherTheorems.ExchangePattern.Basic
import Canon.RingTheory.ClusterAlgebra.Geometric
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.LinearCombination

/-!
# The exchange matrices and the coefficients of an exchange pattern

The fourth axiom of an exchange pattern compares quotients of monomials. Here it is split into a
rule for the exponents, which is matrix mutation, and a rule for the coefficients.

* `FurtherTheorems.ExchangePatterns.exchangeMatrix_step`: matrix mutation.
* `FurtherTheorems.ExchangePatterns.coeffRatio_step`: the change of the quotients of coefficients.
-/

open MvPolynomial ClusterAlgebra

namespace FurtherTheorems.ExchangePatterns

open ExchangePatternsModel

variable {P I : Type*} [CommGroup P]

/-- The monomials with coefficient in `P`, as a homomorphism. -/
noncomputable def monomials :
    P × Multiplicative (I →₀ ℕ) →* MvPolynomial I (MonoidAlgebra ℤ P) where
  toFun m := monomial m.2.toAdd (MonoidAlgebra.of ℤ P m.1)
  map_one' := by
    rw [Prod.fst_one, map_one]
    rfl
  map_mul' m m' := by rw [monomial_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_mul]

/-- A monomial determines its coefficient and its exponents. -/
theorem monomials_injective : Function.Injective (monomials (P := P) (I := I)) := by
  rintro ⟨p, e⟩ ⟨q, f⟩ h
  rcases (monomial_eq_monomial_iff _ _ _ _).1 h with ⟨h2, h3⟩ | ⟨h2, -⟩
  · exact Prod.ext (MonoidAlgebra.of_injective h3) (Multiplicative.toAdd.injective h2)
  · exact absurd h2 (by simp)

/-- The coefficient and the exponents of a monomial. -/
def pair (m : ExchangeMonomial P I) : P × Multiplicative (I →₀ ℕ) := (m.coeff, .ofAdd m.exp)

/-- The value of a polynomial at the variables of the ambient field. -/
theorem aeval_var (p : MvPolynomial I (MonoidAlgebra ℤ P)) :
    aeval (AmbientField.var : I → AmbientField P I) p = algebraMap _ _ p := by
  have h := aeval_algebraMap_apply (AmbientField P I) (X : I → MvPolynomial I (MonoidAlgebra ℤ P)) p
  rw [aeval_X_left_apply] at h
  exact h

section Update

variable [DecidableEq I]

/-- The value of a monomial after one variable has been changed. -/
theorem aeval_update_mul (x : I → AmbientField P I) (m : ExchangeMonomial P I) (j : I)
    (y : AmbientField P I) :
    aeval (Function.update x j y) m.toMvPolynomial * x j ^ m.exp j =
      aeval x m.toMvPolynomial * y ^ m.exp j := by
  rw [ExchangeMonomial.toMvPolynomial, aeval_monomial, aeval_monomial, mul_assoc, mul_assoc]
  congr 1
  simp only [Finsupp.prod]
  have h : ∀ z : I → AmbientField P I, ∏ i ∈ m.exp.support, z i ^ m.exp i =
      z j ^ m.exp j * ∏ i ∈ m.exp.support.erase j, z i ^ m.exp i := fun z => by
    by_cases hj : j ∈ m.exp.support
    · rw [Finset.mul_prod_erase _ (fun i => z i ^ m.exp i) hj]
    · rw [Finsupp.notMem_support_iff.1 hj, pow_zero, one_mul, Finset.erase_eq_of_notMem hj]
  rw [h, h x, Function.update_self]
  rw [Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
  ring

/-- The value of a monomial after one of its variables has been set to zero. -/
theorem aeval_update_zero (x : I → AmbientField P I) (m : ExchangeMonomial P I) {i : I}
    (hi : m.exp i ≠ 0) : aeval (Function.update x i 0) m.toMvPolynomial = 0 := by
  rw [ExchangeMonomial.toMvPolynomial, aeval_monomial, Finsupp.prod,
    Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi), mul_zero]
  rw [Function.update_self, zero_pow hi]

variable [IsDomain (MonoidAlgebra ℤ P)] (M : ExchangePattern P I)

/-- The fourth axiom of an exchange pattern for the path `· —i— t —j— · —i— ·`, without
fractions. -/
theorem ratio_pair (t : RegularTree I) {i j : I} (hij : i ≠ j) :
    pair (M.mono (t.step j) i) * pair (M.mono (t.step i) i) *
        (1, .ofAdd (Finsupp.single j 1)) ^ (2 * (M.mono t i).exp j) *
        pair (M.mono (t.step j) j) ^ (M.mono (t.step i) i).exp j =
      pair (M.mono ((t.step j).step i) i) * pair (M.mono t i) *
        pair (M.mono t j) ^ (M.mono t i).exp j *
        (1, .ofAdd (Finsupp.single j 1)) ^ (2 * (M.mono (t.step i) i).exp j) := by
  set x : I → AmbientField P I := AmbientField.var with hxdef
  set v : ExchangeMonomial P I → AmbientField P I := fun m => aeval x m.toMvPolynomial with hv
  have hv0 : ∀ m, v m ≠ 0 := fun m => (IsPositive.aeval IsPositive.var m).ne_zero
  have hx : x j ≠ 0 := cluster_ne_zero M .root j
  have hvar : algebraMap _ (AmbientField P I)
      (monomials ((1 : P), .ofAdd (Finsupp.single j 1))) = x j := rfl
  have hpair : ∀ m, algebraMap _ (AmbientField P I) (monomials (pair m)) = v m := fun m =>
    (aeval_var m.toMvPolynomial).symm
  have h := M.ratio (t.step i) i j hij
  simp only [step_step, ← hxdef, map_add] at h
  refine monomials_injective (IsFractionRing.injective _ (AmbientField P I) ?_)
  simp only [map_mul, map_pow, hpair, hvar]
  set y := (aeval (Function.update x i 0) (M.mono t j).toMvPolynomial +
    aeval (Function.update x i 0) (M.mono (t.step j) j).toMvPolynomial) / x j with hy
  have hyx : ∀ {z}, aeval (Function.update x i 0) (M.mono t j).toMvPolynomial +
      aeval (Function.update x i 0) (M.mono (t.step j) j).toMvPolynomial = z → y * x j = z :=
    fun {z} hz => by rw [hy, hz, div_mul_cancel₀ _ hx]
  have h1 := aeval_update_mul x (M.mono (t.step i) i) j y
  have h2 := aeval_update_mul x (M.mono t i) j y
  set s₁ := aeval (Function.update x j y) (M.mono (t.step i) i).toMvPolynomial
  set s₂ := aeval (Function.update x j y) (M.mono t i).toMvPolynomial
  change v _ / v _ = _ at h
  change _ = v _ * _ at h1 h2
  have hcongr : ∀ m : ExchangeMonomial P I, m.exp i = 0 →
      aeval (Function.update x i 0) m.toMvPolynomial = v m := fun m hm =>
    aeval_update x i 0 hm
  by_cases he2 : (M.mono t i).exp j = 0
  · rw [he2, pow_zero, mul_one, pow_zero, mul_one] at h2
    rw [he2, mul_zero, pow_zero, mul_one, pow_zero, mul_one]
    by_cases he1 : (M.mono (t.step i) i).exp j = 0
    · rw [he1, pow_zero, mul_one, pow_zero, mul_one] at h1
      rw [he1, mul_zero, pow_zero, mul_one, pow_zero, mul_one]
      rw [h1, h2] at h
      rw [(div_eq_div_iff (hv0 _) (hv0 _)).1 h, mul_comm]
    · have hn2 : (M.mono t j).exp i ≠ 0 := by
        have := (M.exp_iff (t.step i) i j).1 he1
        rwa [step_step] at this
      have hy' := hyx (by rw [aeval_update_zero x _ hn2, hcongr _ (M.exp_step t j i hn2), zero_add])
      have hs1 : s₁ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h1
        refine mul_ne_zero (hv0 _) (pow_ne_zero _ ?_) h1.symm
        intro h0
        rw [h0, zero_mul] at hy'
        exact hv0 _ hy'.symm
      have h3 := (div_eq_div_iff (hv0 _) hs1).1 h
      rw [h2] at h3
      rw [← hy', mul_pow]
      linear_combination x j ^ (2 * (M.mono (t.step i) i).exp j) * h3 -
        v (M.mono (t.step j) i) * x j ^ (M.mono (t.step i) i).exp j * h1
  · have he1 : (M.mono (t.step i) i).exp j = 0 := M.exp_step t i j he2
    rw [he1, pow_zero, mul_one, pow_zero, mul_one] at h1
    rw [he1, mul_zero, pow_zero, mul_one, pow_zero, mul_one]
    have hn3 : (M.mono (t.step j) j).exp i ≠ 0 := by
      rw [M.exp_iff, step_step]
      exact he2
    have hn2 : (M.mono t j).exp i = 0 := by
      have := M.exp_step (t.step j) j i hn3
      rwa [step_step] at this
    have hy' := hyx (by rw [aeval_update_zero x _ hn3, hcongr _ hn2, add_zero])
    rw [h1] at h
    have h3 := (div_eq_div_iff (hv0 _) (hv0 _)).1 h
    rw [← hy', mul_pow]
    linear_combination x j ^ (2 * (M.mono t i).exp j) * h3 +
      v (M.mono ((t.step j).step i) i) * x j ^ (M.mono t i).exp j * h2

/-- The exponents in the monomial of a vertex are the positive parts of the exchange matrix. -/
theorem exp_eq_max (t : RegularTree I) (l k : I) :
    ((M.mono t k).exp l : ℤ) = max (M.exchangeMatrix t l k) 0 := by
  have h := M.exp_step t k l
  simp only [ExchangePattern.exchangeMatrix, Matrix.of_apply]
  omega

/-- The exponents in the monomial of a neighbour are the negative parts of the exchange matrix. -/
theorem exp_step_eq_max (t : RegularTree I) (l k : I) :
    ((M.mono (t.step k) k).exp l : ℤ) = max (-M.exchangeMatrix t l k) 0 := by
  have h := M.exp_step t k l
  simp only [ExchangePattern.exchangeMatrix, Matrix.of_apply]
  omega

/-- The diagonal of the exchange matrix vanishes. -/
theorem exchangeMatrix_self (t : RegularTree I) (k : I) : M.exchangeMatrix t k k = 0 := by
  simp [ExchangePattern.exchangeMatrix, M.exp_self]

/-- The exchange matrix is sign-skew-symmetric. -/
theorem exchangeMatrix_neg_iff (t : RegularTree I) (i j : I) :
    M.exchangeMatrix t i j < 0 ↔ 0 < M.exchangeMatrix t j i := by
  have h := M.exp_iff (t.step j) j i
  rw [step_step] at h
  have h1 := exp_eq_max M t j i
  have h2 := exp_step_eq_max M t i j
  omega

/-- The column of the label of an edge changes its sign along the edge. -/
theorem exchangeMatrix_step_self (t : RegularTree I) (l j : I) :
    M.exchangeMatrix (t.step j) l j = -M.exchangeMatrix t l j := by
  simp [ExchangePattern.exchangeMatrix, step_step]

/-- Along an edge the other columns of the exchange matrix change by matrix mutation. -/
theorem exchangeMatrix_step (t : RegularTree I) {i j : I} (hij : i ≠ j) (l : I) :
    M.exchangeMatrix (t.step j) l i = if l = j then -M.exchangeMatrix t j i else
      M.exchangeMatrix t l i + (max (M.exchangeMatrix t l j) 0 * max (M.exchangeMatrix t j i) 0 -
        max (-M.exchangeMatrix t l j) 0 * max (-M.exchangeMatrix t j i) 0) := by
  have h := congrArg (fun m : P × Multiplicative (I →₀ ℕ) => ((m.2.toAdd l : ℕ) : ℤ))
    (ratio_pair M t hij)
  simp only [pair, Prod.snd_mul, Prod.pow_snd, toAdd_mul, toAdd_pow, toAdd_ofAdd,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
    exp_eq_max M t, exp_step_eq_max M t] at h
  rw [ExchangePattern.exchangeMatrix, Matrix.of_apply]
  split_ifs with hl
  · subst hl
    simp [exchangeMatrix_self] at h
    omega
  · simp only [Finsupp.single_eq_of_ne hl, mul_zero, Nat.cast_zero, add_zero] at h
    have h1 : max (M.exchangeMatrix t l i) 0 - max (-M.exchangeMatrix t l i) 0 =
      M.exchangeMatrix t l i := by omega
    linear_combination h + h1

/-- The quotient of the coefficients of the two monomials at an edge. -/
def coeffRatio (t : RegularTree I) (k : I) : P := (M.mono t k).coeff / (M.mono (t.step k) k).coeff

/-- The quotient of the coefficients at an edge is inverted along the edge. -/
theorem coeffRatio_step_self (t : RegularTree I) (j : I) :
    coeffRatio M (t.step j) j = (coeffRatio M t j)⁻¹ := by
  rw [coeffRatio, coeffRatio, step_step, inv_div]

/-- The change of the other quotients of coefficients along an edge. -/
theorem coeffRatio_step (t : RegularTree I) {i j : I} (hij : i ≠ j) :
    coeffRatio M (t.step j) i = coeffRatio M t i *
      (M.mono t j).coeff ^ max (M.exchangeMatrix t j i) 0 *
      (M.mono (t.step j) j).coeff ^ (-max (-M.exchangeMatrix t j i) 0) := by
  have h := congrArg Prod.fst (ratio_pair M t hij)
  simp only [pair, Prod.fst_mul, Prod.pow_fst, one_pow, mul_one] at h
  rw [← exp_eq_max, ← exp_step_eq_max, zpow_neg, zpow_natCast, zpow_natCast, coeffRatio, coeffRatio,
    div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, div_eq_div_iff_mul_eq_mul]
  rw [← mul_assoc, h]
  ac_rfl

end Update

end FurtherTheorems.ExchangePatterns
