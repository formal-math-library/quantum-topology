/-
The first row of a matrix of a fibre, its resultant and the pole of the second row.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleFibre
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The first row of a matrix

The first row of a point of the slice is a pair of polynomials, one of them monic of degree `n`, the
other one of lower degree.  A second row with a given determinant solves a linear system, whose
determinant is the resultant of the pair.  So by Cramer's rule the leading coefficient of the lower
left entry is the quotient of two functions of the first row.  Where the denominator, the resultant,
has a simple zero, the derivatives of the two functions are independent.

## Main definitions

* `SymplecticKhovanov.rowCoeff`: the coefficients of the first row of a point of the slice.
* `SymplecticKhovanov.rowPolynomial`: the two polynomials with given coefficients.
* `SymplecticKhovanov.rowResultant`, `SymplecticKhovanov.coeffResultant`: their resultant, as a
  function of the points and of the coefficients.
* `SymplecticKhovanov.rowSlope p`: the numerator of the leading coefficient for the determinant `p`.
* `SymplecticKhovanov.HasSimpleZero`: the two polynomials have at most one common zero.

## Main results

* `SymplecticKhovanov.rowSlope_rowCoeff`: the leading coefficient as a quotient.
* `SymplecticKhovanov.exists_fderiv_mul_ne`: the derivatives are independent.
-/

open Polynomial FurtherProofs.SeidelSmith
open scoped ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ}

/-- The coefficients of the first row of a point of the slice. -/
def rowCoeff : Slice n →ₗ[ℂ] Fin 2 → Fin n → ℂ :=
  LinearMap.pi fun b => LinearMap.pi fun k =>
    lcoeff ℂ k ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] 0 b ∘ₗ tail

/-- The resultant of the first row. -/
def rowResultant (y : Slice n) : ℂ :=
  resultant (blockPolynomial y 0 0) (blockPolynomial y 0 1) n n

/-- The polynomials of degree less than `n` with the given coefficients. -/
def rowTail (b : Fin 2) : (Fin 2 → Fin n → ℂ) →ₗ[ℂ] ℂ[X] :=
  (degreeLT ℂ n).subtype ∘ₗ (degreeLTEquiv ℂ n).symm.toLinearMap ∘ₗ LinearMap.proj b

theorem rowTail_mem (b : Fin 2) (w : Fin 2 → Fin n → ℂ) : rowTail b w ∈ degreeLT ℂ n :=
  ((degreeLTEquiv ℂ n).symm (w b)).2

/-- Any two polynomials of degree less than `n` have coefficients. -/
theorem exists_rowTail_eq {P : Fin 2 → ℂ[X]} (hP : ∀ b, P b ∈ degreeLT ℂ n) :
    ∃ w : Fin 2 → Fin n → ℂ, ∀ b, rowTail b w = P b :=
  ⟨fun b => degreeLTEquiv ℂ n ⟨P b, hP b⟩, fun b =>
    congrArg Subtype.val ((degreeLTEquiv ℂ n).symm_apply_apply ⟨P b, hP b⟩)⟩

/-- The polynomials with the coefficients of the first row. -/
theorem rowTail_rowCoeff (y : Slice n) (b : Fin 2) : rowTail b (rowCoeff y) = tail y 0 b := by
  have h : (degreeLTEquiv ℂ n).symm (rowCoeff y b) =
      ⟨tail y 0 b, mem_degreeLT.2 (degree_tail_lt y 0 b)⟩ :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  exact congrArg Subtype.val h

/-- The polynomials of the first row with the given coefficients. -/
def rowPolynomial (w : Fin 2 → Fin n → ℂ) (b : Fin 2) : ℂ[X] :=
  Matrix.scalar (Fin 2) (X ^ n) 0 b - rowTail b w

/-- The polynomials of the first row are its entries. -/
theorem rowPolynomial_rowCoeff (y : Slice n) (b : Fin 2) :
    rowPolynomial (rowCoeff y) b = blockPolynomial y 0 b := by
  rw [rowPolynomial, rowTail_rowCoeff]
  rfl

/-- The coefficients of the two polynomials. -/
theorem apply_eq_coeff (w : Fin 2 → Fin n → ℂ) (b : Fin 2) (k : Fin n) : w b k =
    (Matrix.scalar (Fin 2) (X ^ n : ℂ[X]) 0 b - rowPolynomial w b).coeff k := by
  rw [rowPolynomial, sub_sub_cancel]
  exact (congrFun ((degreeLTEquiv ℂ n).apply_symm_apply (w b)) k).symm

theorem rowPolynomial_injective :
    Function.Injective (rowPolynomial : (Fin 2 → Fin n → ℂ) → Fin 2 → ℂ[X]) := fun w w' h =>
  funext fun b => funext fun k => by rw [apply_eq_coeff w, apply_eq_coeff w', h]

theorem rowPolynomial_add_smul (w v : Fin 2 → Fin n → ℂ) (t : ℂ) (b : Fin 2) :
    rowPolynomial (w + t • v) b = rowPolynomial w b - C t * rowTail b v := by
  rw [rowPolynomial, map_add, map_smul, ← sub_sub, smul_eq_C_mul, rowPolynomial]

theorem rowPolynomial_one_mem (w : Fin 2 → Fin n → ℂ) : rowPolynomial w 1 ∈ degreeLT ℂ n := by
  have h : rowPolynomial w 1 = -rowTail 1 w := zero_sub _
  exact h ▸ neg_mem (rowTail_mem 1 w)

theorem monic_rowPolynomial (w : Fin 2 → Fin n → ℂ) : (rowPolynomial w 0).Monic :=
  monic_X_pow_sub (mem_degreeLT.1 (rowTail_mem 0 w))

theorem natDegree_rowPolynomial (w : Fin 2 → Fin n → ℂ) : (rowPolynomial w 0).natDegree = n :=
  natDegree_eq_of_degree_eq_some ((degree_sub_eq_left_of_degree_lt
    (by simpa using mem_degreeLT.1 (rowTail_mem 0 w))).trans (degree_X_pow n))

theorem natDegree_rowPolynomial_le (w : Fin 2 → Fin n → ℂ) :
    ∀ b, (rowPolynomial w b).natDegree ≤ n :=
  Fin.forall_fin_two.2 ⟨(natDegree_rowPolynomial w).le,
    natDegree_le_of_degree_le (mem_degreeLT.1 (rowPolynomial_one_mem w)).le⟩

theorem contDiff_coeff_rowPolynomial (b : Fin 2) (k : ℕ) :
    ContDiff ℂ ω fun w : Fin 2 → Fin n → ℂ => (rowPolynomial w b).coeff k := by
  have h : ∀ w, (rowPolynomial w b).coeff k =
      (Matrix.scalar (Fin 2) (X ^ n : ℂ[X]) 0 b).coeff k - (lcoeff ℂ k ∘ₗ rowTail b) w :=
    fun w => coeff_sub _ _ _
  simp only [h]
  exact contDiff_const.sub (LinearMap.toContinuousLinearMap (lcoeff ℂ k ∘ₗ rowTail b)).contDiff

/-- The resultant of the first row with the given coefficients. -/
def coeffResultant (w : Fin 2 → Fin n → ℂ) : ℂ :=
  resultant (rowPolynomial w 0) (rowPolynomial w 1) n n

/-- The resultant is a function of the first row. -/
theorem coeffResultant_rowCoeff (y : Slice n) : coeffResultant (rowCoeff y) = rowResultant y := by
  rw [coeffResultant, rowPolynomial_rowCoeff, rowPolynomial_rowCoeff, rowResultant]

/-- The Sylvester matrix in terms of polynomials. -/
theorem sylvester_mulVec (w : Fin 2 → Fin n → ℂ) {p q : ℂ[X]} (hp : p ∈ degreeLT ℂ n)
    (hq : q ∈ degreeLT ℂ n) : (sylvester (rowPolynomial w 0) (rowPolynomial w 1) n n).mulVec
      (Fin.addCases (fun j => p.coeff j) fun j => -q.coeff j) = fun j : Fin (n + n) =>
        (rowPolynomial w 1 * p - rowPolynomial w 0 * q).coeff j := by
  have h := LinearMap.toMatrix_mulVec_repr (degreeLT.basisProd ℂ n n) (degreeLT.basis ℂ (n + n))
    (sylvesterMap _ _ (natDegree_rowPolynomial_le w 0) (natDegree_rowPolynomial_le w 1))
      (⟨p, hp⟩, -⟨q, hq⟩)
  rw [degreeLT.basisProd, toMatrix_sylvesterMap'] at h
  convert h using 1
  · congr 1
    ext j
    refine j.addCases (fun j => ?_) fun j => ?_
    · rw [Fin.addCases_left, Module.Basis.repr_reindex_apply, finSumFinEquiv_symm_apply_castAdd,
        Module.Basis.prod_repr_inl]
      rfl
    · rw [Fin.addCases_right, Module.Basis.repr_reindex_apply, finSumFinEquiv_symm_apply_natAdd,
        Module.Basis.prod_repr_inr]
      exact (coeff_neg _ _).symm
  · ext j
    rw [sub_eq_neg_add, ← mul_neg]
    rfl

/-- If the resultant is zero, there is a common zero. -/
theorem exists_rowPolynomial_eq {m : ℕ} {w : Fin 2 → Fin (m + 1) → ℂ} (hw : coeffResultant w = 0) :
    ∃ (t : ℂ) (P Q : ℂ[X]), P.Monic ∧ P.natDegree = m ∧ Q ∈ degreeLT ℂ m ∧
      rowPolynomial w 0 = (X - C t) * P ∧ rowPolynomial w 1 = (X - C t) * Q := by
  have h1 := monic_rowPolynomial w
  have h2 := natDegree_rowPolynomial w
  have h3 := resultant_add_right_deg (rowPolynomial w 0) (rowPolynomial w 1) (m + 1) _
    (m + 1 - (rowPolynomial w 1).natDegree) le_rfl
  have h4 := h1.coeff_natDegree
  rw [h2] at h4
  rw [Nat.add_sub_cancel' (natDegree_rowPolynomial_le w 1), h4, one_pow, one_mul] at h3
  have h5 : ¬IsCoprime (rowPolynomial w 0) (rowPolynomial w 1) := fun h5 =>
    resultant_ne_zero _ _ h5 (by rw [h2, ← h3]; exact hw)
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ] at h5
  push Not at h5
  obtain ⟨t, ht0, ht1⟩ := h5
  obtain ⟨P, hP⟩ := dvd_iff_isRoot.2 (by simpa using ht0 : IsRoot (rowPolynomial w 0) t)
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 (by simpa using ht1 : IsRoot (rowPolynomial w 1) t)
  have h6 : P.Monic := (monic_X_sub_C t).of_mul_monic_left (hP ▸ h1)
  rw [hP, (monic_X_sub_C t).natDegree_mul h6, natDegree_X_sub_C, add_comm] at h2
  refine ⟨t, P, Q, h6, Nat.succ.inj h2, ?_, hP, hQ⟩
  have h8 := mem_degreeLT.1 (rowPolynomial_one_mem w)
  rw [hQ, degree_mul, degree_X_sub_C, Nat.cast_add, add_comm, Nat.cast_one] at h8
  exact mem_degreeLT.2 ((WithBot.add_lt_add_iff_right WithBot.one_ne_bot).1 h8)

section Cramer

variable {m : ℕ} {w : Fin 2 → Fin (m + 1) → ℂ}

/-- A determinant of Cramer's rule for the Sylvester matrix of a first row. -/
def rowCramer (w : Fin 2 → Fin (m + 1) → ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  LinearMap.proj (Fin.castAdd (m + 1) (Fin.last m)) ∘ₗ
    Matrix.cramer (sylvester (rowPolynomial w 0) (rowPolynomial w 1) (m + 1) (m + 1)) ∘ₗ
      LinearMap.pi fun j => lcoeff ℂ j

/-- **Cramer's rule.** -/
theorem rowCramer_apply (w : Fin 2 → Fin (m + 1) → ℂ) {p q : ℂ[X]} (hp : p ∈ degreeLT ℂ (m + 1))
    (hq : q ∈ degreeLT ℂ (m + 1)) : rowCramer w (rowPolynomial w 1 * p - rowPolynomial w 0 * q) =
      coeffResultant w * p.coeff m := by
  change Matrix.cramer _ (fun j : Fin (m + 1 + (m + 1)) =>
    (rowPolynomial w 1 * p - rowPolynomial w 0 * q).coeff j) _ = _
  rw [← sylvester_mulVec w hp hq, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Fin.addCases_left,
    smul_eq_mul, coeffResultant, resultant, Fin.val_last]

/-- If the determinant is not zero, the equation `P₁ p = P₀ q` has only one solution up to
multiples. -/
theorem eq_zero_of_rowCramer_ne_zero {g : ℂ[X]} (h : rowCramer w g ≠ 0) {p q : ℂ[X]}
    (hp : p ∈ degreeLT ℂ m) (hq : q ∈ degreeLT ℂ (m + 1))
    (hpq : rowPolynomial w 1 * p = rowPolynomial w 0 * q) : p = 0 ∧ q = 0 := by
  have h1 := sylvester_mulVec w (degreeLT_mono m.le_succ hp) hq
  rw [hpq, sub_self] at h1
  set i := Fin.castAdd (m + 1) (Fin.last m)
  have h2 : ∀ {A : Matrix (Fin (m + 1 + (m + 1))) (Fin (m + 1 + (m + 1))) ℂ} {b v},
      Matrix.cramer A b i ≠ 0 → v i = 0 → A.mulVec v = 0 → v = 0 := fun {A b v} hA hv hAv =>
    Matrix.eq_zero_of_mulVec_eq_zero (Matrix.cramer_apply A b _ ▸ hA) <| hAv ▸ funext fun k => by
      rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain rfl | hj := eq_or_ne j i
      · rw [hv, mul_zero, mul_zero]
      · rw [Matrix.updateCol_ne hj]
  have h3 := h2 h (by
    rw [Fin.addCases_left]
    exact coeff_eq_zero_of_degree_lt (mem_degreeLT.1 hp)) h1
  have h4 : p = 0 := by
    ext k
    by_cases hk : k < m + 1
    · have h4 := congrFun h3 (Fin.castAdd (m + 1) ⟨k, hk⟩)
      rwa [Fin.addCases_left] at h4
    · exact coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 hp).trans_le
        (Nat.cast_le.2 (m.le_succ.trans (not_lt.1 hk))))
  rw [h4, mul_zero] at hpq
  exact ⟨h4, (mul_eq_zero.1 hpq.symm).resolve_left (monic_rowPolynomial w).ne_zero⟩

theorem contDiff_rowCramer {g : (Fin 2 → Fin (m + 1) → ℂ) → ℂ[X]}
    (hg : ∀ k, ContDiff ℂ ω fun w => (g w).coeff k) : ContDiff ℂ ω fun w => rowCramer w (g w) := by
  have h : ∀ w, rowCramer w (g w) = (Matrix.updateCol
    (sylvester (rowPolynomial w 0) (rowPolynomial w 1) (m + 1) (m + 1))
      (Fin.castAdd (m + 1) (Fin.last m)) fun j : Fin (m + 1 + (m + 1)) => (g w).coeff j).det :=
    fun _ => rfl
  simp only [h, Matrix.det_apply']
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun j _ => ?_)
  simp only [Matrix.updateCol_apply]
  split_ifs
  · exact hg _
  · refine j.addCases (fun j => ?_) fun j => ?_
    · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      exacts [contDiff_coeff_rowPolynomial _ _, contDiff_const]
    · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      exacts [contDiff_coeff_rowPolynomial _ _, contDiff_const]

/-- The resultant is holomorphic. -/
theorem contDiff_coeffResultant :
    ContDiff ℂ ω (coeffResultant : (Fin 2 → Fin (m + 1) → ℂ) → ℂ) := by
  have h : ∀ w : Fin 2 → Fin (m + 1) → ℂ,
      coeffResultant w = rowCramer w (X ^ m * rowPolynomial w 1) := fun w => by
    have h1 := rowCramer_apply w (X_pow_mem_degreeLT m) (zero_mem _)
    rw [mul_zero, sub_zero, coeff_X_pow_self, mul_one, mul_comm] at h1
    exact h1.symm
  simp only [funext h]
  refine contDiff_rowCramer fun k => ?_
  simp only [coeff_X_pow_mul']
  split_ifs
  exacts [contDiff_coeff_rowPolynomial _ _, contDiff_const]

/-- The resultant times the leading coefficient of `C`, if `(C, E)` is a second row with which the
determinant is `p`. -/
def rowSlope (p : ℂ[X]) (w : Fin 2 → Fin (m + 1) → ℂ) : ℂ :=
  rowCramer w (X ^ (m + 1) * rowPolynomial w 0 - p)

/-- The leading coefficient of the entry `P` of a second row `(P, Q)` with the determinant `f p`. -/
theorem mul_rowSlope {p : ℂ[X]} {f : ℂ} {P Q : ℂ[X]} (hP : P ∈ degreeLT ℂ (m + 1))
    (hQ : Q - C f * X ^ (m + 1) ∈ degreeLT ℂ (m + 1))
    (h : rowPolynomial w 0 * Q - rowPolynomial w 1 * P = C f * p) :
    f * rowSlope p w = coeffResultant w * P.coeff m := by
  rw [← rowCramer_apply w hP hQ, rowSlope, ← smul_eq_mul, ← map_smul, smul_eq_C_mul]
  congr 1
  linear_combination (exp := 1) h

/-- The numerator of the slope is holomorphic. -/
theorem contDiff_rowSlope (p : ℂ[X]) :
    ContDiff ℂ ω (rowSlope p : (Fin 2 → Fin (m + 1) → ℂ) → ℂ) := by
  refine contDiff_rowCramer fun k => ?_
  simp only [coeff_sub, coeff_X_pow_mul']
  split_ifs
  exacts [(contDiff_coeff_rowPolynomial _ _).sub contDiff_const, contDiff_const]

/-- The derivative of a function which along a line is the time times a determinant. -/
theorem fderiv_eq_rowCramer {v : Fin 2 → Fin (m + 1) → ℂ} {F : (Fin 2 → Fin (m + 1) → ℂ) → ℂ}
    {g : ℂ[X]} (hF : DifferentiableAt ℂ F w)
    (h : ∀ t : ℂ, F (w + t • v) = t * rowCramer (w + t • v) g) :
    fderiv ℂ F w v = rowCramer w g := by
  have h1 : DifferentiableAt ℂ (fun t : ℂ => rowCramer (w + t • v) g) 0 :=
    ((contDiff_rowCramer (g := fun _ => g) fun _ => contDiff_const).differentiable (by simp)
      _).comp _ (by fun_prop)
  refine hF.hasFDerivAt.hasLineDerivAt v |>.unique ?_
  exact (((hasDerivAt_id (0 : ℂ)).mul h1.hasDerivAt).congr_deriv (by simp)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall h)

/-- The derivative of the resultant where it is zero. -/
theorem fderiv_coeffResultant {P Q : ℂ[X]} (hP : P.Monic) (hm : P.natDegree = m)
    (hQ : Q ∈ degreeLT ℂ m) (h : rowPolynomial w 1 * P = rowPolynomial w 0 * Q)
    (v : Fin 2 → Fin (m + 1) → ℂ) :
    fderiv ℂ coeffResultant w v = rowCramer w (rowTail 0 v * Q - rowTail 1 v * P) := by
  refine fderiv_eq_rowCramer (contDiff_coeffResultant.differentiable (by simp) w) fun t => ?_
  have h1 := rowCramer_apply (w + t • v) (p := P) (mem_degreeLT.2 ((degree_eq_natDegree
    hP.ne_zero).trans_lt (Nat.cast_lt.2 (hm ▸ P.natDegree.lt_succ_self))))
      (degreeLT_mono m.le_succ hQ)
  have h2 := hP.coeff_natDegree
  rw [hm] at h2
  rw [h2, mul_one] at h1
  rw [← h1, ← smul_eq_mul t, ← map_smul, smul_eq_C_mul, rowPolynomial_add_smul,
    rowPolynomial_add_smul]
  congr 1
  linear_combination (exp := 1) h

/-- The derivative of the slope where the resultant is zero. -/
theorem fderiv_rowSlope {p P Q : ℂ[X]} (hP : P ∈ degreeLT ℂ (m + 1))
    (hQ : Q - X ^ (m + 1) ∈ degreeLT ℂ (m + 1))
    (h : rowPolynomial w 0 * Q - rowPolynomial w 1 * P = p) (v : Fin 2 → Fin (m + 1) → ℂ) :
    fderiv ℂ (rowSlope p) w v = P.coeff m * fderiv ℂ coeffResultant w v -
      rowCramer w (rowTail 0 v * Q - rowTail 1 v * P) := by
  have h1 := contDiff_coeffResultant.differentiable (by simp) w
  have h2 := (contDiff_rowSlope p).differentiable (by simp) w
  have h3 := fderiv_eq_rowCramer (v := v) (h2.sub (h1.const_mul (P.coeff m)))
    (g := -(rowTail 0 v * Q - rowTail 1 v * P)) fun t => by
      rw [Pi.sub_apply, mul_comm (P.coeff m), ← rowCramer_apply _ hP hQ, rowSlope, ← map_sub,
        ← smul_eq_mul t, ← map_smul, smul_eq_C_mul, rowPolynomial_add_smul, rowPolynomial_add_smul]
      congr 1
      linear_combination (exp := 1) h
  rw [fderiv_sub h2 (h1.const_mul _), fderiv_const_mul h1, map_neg] at h3
  exact (sub_eq_iff_eq_add'.1 h3).trans (sub_eq_add_neg _ _).symm

/-- The polynomials of the row have no common divisor of degree two. -/
def HasSimpleZero (w : Fin 2 → Fin (m + 1) → ℂ) : Prop :=
  ∀ p ∈ degreeLT ℂ m, ∀ q ∈ degreeLT ℂ (m + 1), rowPolynomial w 1 * p = rowPolynomial w 0 * q →
    p = 0 ∧ q = 0

/-- A second row is determined by the determinant and, at a zero of the resultant, by the leading
coefficient. -/
theorem HasSimpleZero.eq_zero (hw : HasSimpleZero w) {p q : ℂ[X]} (hp : p ∈ degreeLT ℂ (m + 1))
    (hq : q ∈ degreeLT ℂ (m + 1)) (h : rowPolynomial w 1 * p = rowPolynomial w 0 * q)
    (h0 : coeffResultant w ≠ 0 ∨ p.coeff m = 0) : p = 0 ∧ q = 0 := by
  refine hw p (mem_degreeLT.2 (degree_lt_of_coeff_eq_zero (mem_degreeLT.1 hp)
    (h0.elim (fun h0 => ?_) id))) q hq h
  have h1 := rowCramer_apply w hp hq
  rw [h, sub_self, map_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left h0

/-- Near a simple zero of the resultant there is at most one common zero. -/
theorem eventually_hasSimpleZero (h0 : coeffResultant w = 0) {u : Fin 2 → Fin (m + 1) → ℂ}
    (hu : fderiv ℂ coeffResultant w u ≠ 0) : ∀ᶠ w' in 𝓝 w, HasSimpleZero w' := by
  obtain ⟨t, P, Q, hP, hm, hQ, h1, h2⟩ := exists_rowPolynomial_eq h0
  rw [fderiv_coeffResultant hP hm hQ (by rw [h1, h2]; ring)] at hu
  filter_upwards [(contDiff_rowCramer fun _ => contDiff_const).continuous.continuousAt.eventually_ne
    hu] with w' hw' p hp q hq h using eq_zero_of_rowCramer_ne_zero hw' hp hq h

end Cramer

section Independent

theorem blockPolynomial_one_zero_mem (y : Slice n) : blockPolynomial y 1 0 ∈ degreeLT ℂ n := by
  have h : blockPolynomial y 1 0 = -tail y 1 0 := zero_sub _
  exact h ▸ neg_mem (mem_degreeLT.2 (degree_tail_lt y 1 0))

theorem blockPolynomial_one_one_sub_mem (y : Slice n) :
    blockPolynomial y 1 1 - X ^ n ∈ degreeLT ℂ n := by
  have h : blockPolynomial y 1 1 - X ^ n = -tail y 1 1 := sub_sub_cancel_left _ _
  exact h ▸ neg_mem (mem_degreeLT.2 (degree_tail_lt y 1 1))

variable {m : ℕ} {μ : Fin (2 * (m + 1)) → ℂ} {y : Slice (m + 1)}

/-- The slope at the points of a fibre. -/
theorem rowSlope_rowCoeff (hy : y ∈ fibre (m + 1) μ) : rowSlope (fibrePolynomial μ) (rowCoeff y) =
    coeffResultant (rowCoeff y) * (blockPolynomial y 1 0).coeff m := by
  have h := mul_rowSlope (p := fibrePolynomial μ) (w := rowCoeff y) (f := 1)
    (blockPolynomial_one_zero_mem y) (by
      rw [C_1, one_mul]
      exact blockPolynomial_one_one_sub_mem y) (by
        rw [C_1, one_mul, rowPolynomial_rowCoeff, rowPolynomial_rowCoeff, ← mem_fibre_iff.1 hy,
          Matrix.det_fin_two])
  rwa [one_mul] at h

/-- **The derivatives of the resultant and of the slope are independent** at the points of a fibre
at which the resultant is zero, but not its derivative. -/
theorem exists_fderiv_mul_ne (hμ : Function.Injective μ) (hy : y ∈ fibre (m + 1) μ)
    (h0 : coeffResultant (rowCoeff y) = 0) {u : Fin 2 → Fin (m + 1) → ℂ}
    (hu : fderiv ℂ coeffResultant (rowCoeff y) u ≠ 0) :
    ∃ v, fderiv ℂ (rowSlope (fibrePolynomial μ)) (rowCoeff y) v *
      fderiv ℂ coeffResultant (rowCoeff y) u ≠ fderiv ℂ coeffResultant (rowCoeff y) v *
        fderiv ℂ (rowSlope (fibrePolynomial μ)) (rowCoeff y) u := by
  by_contra! h
  obtain ⟨t, P, Q, hP, hm, hQ, h1, h2⟩ := exists_rowPolynomial_eq h0
  have hPn : P ∈ degreeLT ℂ (m + 1) := mem_degreeLT.2 ((degree_eq_natDegree hP.ne_zero).trans_lt
    (Nat.cast_lt.2 (by omega)))
  have hQn : Q ∈ degreeLT ℂ (m + 1) := degreeLT_mono m.le_succ hQ
  have hM := isMonicOfDegree_blockPolynomial y
  have hdet := mem_fibre_iff.1 hy
  rw [Matrix.det_fin_two] at hdet
  have hα := fderiv_coeffResultant hP hm hQ (by rw [h1, h2]; ring)
  have hβ := fderiv_rowSlope (p := fibrePolynomial μ) (w := rowCoeff y)
    (blockPolynomial_one_zero_mem y) (blockPolynomial_one_one_sub_mem y)
      (by rw [rowPolynomial_rowCoeff, rowPolynomial_rowCoeff, hdet])
  generalize fderiv ℂ coeffResultant (rowCoeff y) = α at *
  generalize fderiv ℂ (rowSlope (fibrePolynomial μ)) (rowCoeff y) = β at *
  set c := (blockPolynomial y 1 0).coeff m - β u / α u with hc
  let M : Matrix (Fin 2) (Fin 2) ℂ[X] := !![blockPolynomial y 0 0, blockPolynomial y 0 1;
    blockPolynomial y 1 0 - C c * P, blockPolynomial y 1 1 - C c * Q]
  have hc0 : ∀ {S : ℂ[X]} (a : ℂ), S ∈ degreeLT ℂ (m + 1) → (C a * S).natDegree ≤ m + 1 ∧
      (C a * S).coeff (m + 1) = 0 := fun a hS =>
    have hS' := mem_degreeLT.1 (C_mul_mem_degreeLT a hS)
    ⟨natDegree_le_of_degree_le hS'.le, coeff_eq_zero_of_degree_lt hS'⟩
  have hMn : IsMonicOfDegree (m + 1) M := by
    constructor
    · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨hM.natDegree_le 0 0,
        hM.natDegree_le 0 1⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · exact (natDegree_sub_le_of_le (hM.natDegree_le 1 0) (hc0 c hPn).1).trans (max_self _).le
      · exact (natDegree_sub_le_of_le (hM.natDegree_le 1 1) (hc0 c hQn).1).trans (max_self _).le
    · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨hM.coeff_eq 0 0, hM.coeff_eq 0 1⟩,
        Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · exact (coeff_sub _ _ _).trans (by rw [(hc0 c hPn).2, hM.coeff_eq, sub_zero])
      · exact (coeff_sub _ _ _).trans (by rw [(hc0 c hQn).2, hM.coeff_eq, sub_zero])
  have hMd : M.det = fibrePolynomial μ := by
    rw [Matrix.det_fin_two_of, ← hdet, ← rowPolynomial_rowCoeff, ← rowPolynomial_rowCoeff, h1, h2]
    ring
  have hdeg : ∀ {S : ℂ[X]} b, S.natDegree ≤ m → rowTail b u * S ∈ degreeLT ℂ (2 * (m + 1) - 1) :=
    fun b hS => by
      rw [show 2 * (m + 1) - 1 = m + 1 + m by omega, mul_comm]
      exact mul_mem_degreeLT hS (rowTail_mem b u)
  obtain ⟨R, hR, -, hR'⟩ := hMn.exists_mixedDet_eq (Nat.le_add_left 1 m) (exists_eval_ne_zero hMd
    fun i j h => hμ (sub_left_injective h)) (q := rowTail 0 u * Q - rowTail 1 u * P) (mem_degreeLT.1
      (sub_mem (hdeg 0 (natDegree_le_of_degree_le (mem_degreeLT.1 hQ).le)) (hdeg 1 hm.le)))
  obtain ⟨v, hv⟩ := exists_rowTail_eq (P := R 0) fun b => mem_degreeLT.2 (hR 0 b)
  have h3 := rowCramer_apply (rowCoeff y) (mem_degreeLT.2 (hR 1 0)) (mem_degreeLT.2 (hR 1 1))
  refine hu ((hα u).trans ?_)
  have h4 : rowTail 0 u * Q - rowTail 1 u * P =
      (rowTail 0 v * blockPolynomial y 1 1 - rowTail 1 v * blockPolynomial y 1 0) -
        C c * (rowTail 0 v * Q - rowTail 1 v * P) -
          (rowPolynomial (rowCoeff y) 1 * R 1 0 - rowPolynomial (rowCoeff y) 0 * R 1 1) := by
    rw [← hR', hv, hv, mixedDet, rowPolynomial_rowCoeff, rowPolynomial_rowCoeff]
    change blockPolynomial y 0 0 * R 1 1 + (blockPolynomial y 1 1 - C c * Q) * R 0 0 -
      blockPolynomial y 0 1 * R 1 0 - (blockPolynomial y 1 0 - C c * P) * R 0 1 = _
    ring
  have h5 : β v = β u / α u * α v := by
    rw [div_mul_eq_mul_div, eq_div_iff hu]
    linear_combination h v
  rw [h4, map_sub, map_sub, h3, ← smul_eq_C_mul, map_smul, ← hα, h0, smul_eq_mul, hc]
  linear_combination hβ v - h5

end Independent

end SymplecticKhovanov
