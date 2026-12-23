import Canon.Lemmas.ClassicalLanglands.Exponential.Contraction
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Poincaré lemma for polynomial forms

Over an algebra over the rational numbers every closed polynomial form of positive degree on affine
space is exact, by contraction with the Euler vector field.

## Main results

* `FurtherNotions.LanglandsTests.exists_differential_eq`
-/

noncomputable section

open MvPolynomial DeRhamContraction

namespace FurtherNotions.LanglandsTests

variable {k σ : Type*} [CommRing k] [Algebra ℚ k]

/-- Division of each monomial by its degree raised by `q`. -/
def divDegree (q : ℕ) : MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  (basisMonomials σ k).constr k fun d => monomial d (algebraMap ℚ k (d.degree + q : ℕ)⁻¹)

theorem divDegree_monomial (q : ℕ) (d : σ →₀ ℕ) (a : k) :
    divDegree q (monomial d a) = monomial d (a * algebraMap ℚ k (d.degree + q : ℕ)⁻¹) := by
  have h : monomial d a = a • basisMonomials σ k d := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, divDegree, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

/-- A derivative lowers the degree by one. -/
theorem pderiv_divDegree (q : ℕ) (i : σ) (p : MvPolynomial σ k) :
    pderiv i (divDegree q p) = divDegree (q + 1) (pderiv i p) := by
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' => rw [map_add, map_add, hp, hp', map_add, map_add]
  | monomial d a =>
    rw [divDegree_monomial, pderiv_monomial, pderiv_monomial, divDegree_monomial]
    rcases Nat.eq_zero_or_pos (d i) with h | h
    · simp [h]
    · have e : (d - Finsupp.single i 1).degree + (q + 1) = d.degree + q := by
        conv_rhs => rw [← Finsupp.sub_add_single_one_cancel h.ne', map_add, Finsupp.degree_single]
        ring
      rw [e, mul_right_comm]

variable [Fintype σ]

/-- Euler's identity. -/
theorem sum_X_mul_pderiv_divDegree {q : ℕ} (hq : q ≠ 0) (p : MvPolynomial σ k) :
    ∑ i, X i * pderiv i (divDegree q p) + q • divDegree q p = p := by
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' =>
    conv_rhs => rw [← hp, ← hp']
    simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib]
    abel
  | monomial d a =>
    rw [divDegree_monomial]
    simp only [X_mul_pderiv_monomial]
    rw [← Finset.sum_smul, ← Finsupp.degree_eq_sum, ← add_smul, ← map_nsmul, nsmul_eq_mul,
      mul_left_comm, ← map_natCast (algebraMap ℚ k), ← map_mul, mul_inv_cancel₀ (by positivity),
      map_one, mul_one]

variable {D : (σ → k) →ₗ[k] Module.End k (MvPolynomial σ k)}
  (hD : ∀ v p, D v p = ∑ i, v i • pderiv i p)

include hD in
omit [Algebra ℚ k] in
/-- The product rule for the derivative along a constant vector field. -/
theorem apply_X_mul (v : σ → k) (i : σ) (p : MvPolynomial σ k) :
    D v (X i * p) = v i • p + X i * D v p := by
  classical
  simp only [hD, pderiv_mul, pderiv_X, smul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_smul_comm]
  congr 1
  rw [Finset.sum_eq_single i (by simp +contextual) (by simp)]
  simp

include hD in
/-- The derivative along a constant vector field lowers the degree by one. -/
theorem apply_divDegree (q : ℕ) (v : σ → k) (p : MvPolynomial σ k) :
    D v (divDegree q p) = divDegree (q + 1) (D v p) := by
  simp only [hD, pderiv_divDegree, map_sum, map_smul]

include hD in
/-- **The Poincaré lemma** for polynomial forms. -/
theorem exists_differential_eq {n : ℕ} {ω : (σ → k) [⋀^Fin (n + 1)]→ₗ[k] MvPolynomial σ k}
    (hω : differential D ω = 0) : ∃ η, differential D η = ω := by
  classical
  refine ⟨∑ i, (LinearMap.mulLeft k (X i) ∘ₗ divDegree (n + 1)).compAlternatingMap
    (ω.curryLeft (Pi.single i 1)), AlternatingMap.ext fun v => ?_⟩
  have h1 : ∀ i, ∑ a : Fin (n + 1), (-1 : ℤ) ^ (a : ℕ) •
      D (v a) (ω (Matrix.vecCons (Pi.single i 1) (a.removeNth v))) = pderiv i (ω v) := fun i => by
    have h := differential_apply_vecCons D ω (Pi.single i 1) v
    rw [hω, AlternatingMap.zero_apply, eq_comm, sub_eq_zero, differential_apply] at h
    refine h.symm.trans ?_
    rw [hD, Finset.sum_eq_single i (by simp +contextual) (by simp)]
    simp
  have hs : ∀ (θ : σ → (σ → k) [⋀^Fin n]→ₗ[k] MvPolynomial σ k) w, (∑ i, θ i) w = ∑ i, θ i w :=
    fun θ w => map_sum (AddMonoidHom.mk' (fun η : (σ → k) [⋀^Fin n]→ₗ[k] MvPolynomial σ k => η w)
      fun _ _ => rfl) θ _
  have h2 : ∀ a : Fin (n + 1), (-1 : ℤ) ^ (a : ℕ) • ∑ i, v a i •
      ω (Matrix.vecCons (Pi.single i 1) (a.removeNth v)) = ω v := fun a => by
    have h : ∑ i, v a i • Pi.single i (1 : k) = v a := by
      simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
    have e : ω.curryLeft (v a) (a.removeNth v) = ∑ i, v a i •
        ω (Matrix.vecCons (Pi.single i 1) (a.removeNth v)) := by
      conv_lhs => rw [← h, map_sum, hs]
      simp only [map_smul, AlternatingMap.smul_apply, AlternatingMap.curryLeft_apply_apply]
    rw [← e, AlternatingMap.curryLeft_apply_apply, ← AlternatingMap.map_insertNth,
      Fin.insertNth_removeNth, Function.update_eq_self]
  rw [differential_apply]
  simp only [hs, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, AlternatingMap.curryLeft_apply_apply, map_sum, apply_X_mul hD,
    apply_divDegree hD, smul_add, Finset.sum_add_distrib]
  refine Eq.trans ?_ (sum_X_mul_pderiv_divDegree n.succ_ne_zero (ω v))
  rw [add_comm]
  refine congrArg₂ _ ?_ ?_
  · simp only [← h1, pderiv_divDegree, map_sum, map_zsmul, Finset.mul_sum, Finset.smul_sum,
      mul_smul_comm]
    exact Finset.sum_comm
  · simp only [← map_smul, ← map_sum, ← map_zsmul, h2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_nsmul]

end FurtherNotions.LanglandsTests
