/-
Traces of symmetrised products in the representations of `sl_2`.
-/
import Canon.Lemmas.LieSuper.SlTwoTrace.Spin
import Canon.Lemmas.LieSuper.SlTwoTrace.Trace
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.GroupTheory.Perm.Basic

/-!
# Traces of symmetrised products

A symmetric function of words is known from its values on powers of linear combinations. So the
trace in dimension `n` of a symmetrised product of the spin matrices is the power sum of the
weights times a moment of a standard Gaussian vector in the three coordinates, which is the value
of `SlTwoTrace.spinTrace`.

## Main results

* `SlTwoTrace.sum_perm_eq_zero_of_forall`
* `SlTwoTrace.sum_perm_trace_spinMatrix`
* `SlTwoTrace.spinTrace_prod`
-/

noncomputable section

open Finset MvPolynomial Nat

namespace SlTwoTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of times each letter occurs. -/
def content {k : ℕ} (f : Fin k → ι) : ι →₀ ℕ :=
  ∑ i, Finsupp.single (f i) 1

omit [Fintype ι] in
/-- The content of a word at `a` counts the positions carrying `a`. -/
theorem content_apply {k : ℕ} (f : Fin k → ι) (a : ι) :
    content f a = (univ.filter fun i => f i = a).card := by
  simp [content, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]

omit [Fintype ι] in
/-- Words with the same content are rearrangements of each other. -/
theorem exists_perm_of_content_eq {k : ℕ} {f g : Fin k → ι} (h : content f = content g) :
    ∃ σ : Equiv.Perm (Fin k), f ∘ σ = g := by
  have e : ∀ a, {i // g i = a} ≃ {i // f i = a} := fun a => Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← content_apply, ← content_apply, h])
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => Equiv.ofFiberEquiv_map e i⟩

/-- A function of words whose sum against the products of any numbers vanishes has vanishing
symmetrisations. -/
theorem sum_perm_eq_zero_of_forall {K : Type*} [Field K] [Infinite K] {k : ℕ}
    (G : (Fin k → ι) → K)
    (h : ∀ t : ι → K, ∑ f : Fin k → ι, (∏ i, t (f i)) * G f = 0) (f : Fin k → ι) :
    ∑ σ : Equiv.Perm (Fin k), G (f ∘ σ) = 0 := by
  have hprod : ∀ g : Fin k → ι, ∏ i, (X (g i) : MvPolynomial ι K) = monomial (content g) 1 := by
    intro g
    simp only [content, X, monomial_sum_one]
  have hpoly : ∑ g : Fin k → ι, C (G g) * ∏ i, X (g i) = (0 : MvPolynomial ι K) :=
    MvPolynomial.funext fun t => by
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, map_zero]
      rw [← h t]
      exact sum_congr rfl fun g _ => mul_comm _ _
  have hclass : ∑ g : Fin k → ι with content g = content f, G g = 0 := by
    have h0 := congrArg (coeff (content f)) hpoly
    simp only [coeff_sum, hprod, C_mul_monomial, mul_one, coeff_monomial, coeff_zero] at h0
    rw [sum_filter]
    exact h0
  have hmem : ∀ σ : Equiv.Perm (Fin k), content (f ∘ σ) = content f := fun σ =>
    Equiv.sum_comp σ fun i => Finsupp.single (f i) 1
  rw [← sum_fiberwise_of_maps_to
    (t := univ.filter fun g : Fin k → ι => content g = content f)
    (g := fun σ : Equiv.Perm (Fin k) => f ∘ σ) fun σ _ => mem_filter.2 ⟨mem_univ _, hmem σ⟩]
  rw [sum_congr rfl fun g hg => ?_, ← mul_sum, hclass, mul_zero]
  · exact ((univ.filter fun σ : Equiv.Perm (Fin k) => f ∘ σ = f).card : K)
  · obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_content_eq (mem_filter.1 hg).2.symm
    rw [sum_congr rfl (g := fun _ => G g) fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const,
      nsmul_eq_mul]
    congr 2
    refine card_equiv (Equiv.mulRight σ₀⁻¹) fun σ => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight, Equiv.Perm.coe_mul, ← hσ₀]
    constructor
    · intro h'
      funext i
      have := congrFun h' (σ₀⁻¹ i)
      simpa using this
    · intro h'
      funext i
      have := congrFun h' (σ₀ i)
      simpa using this

omit [DecidableEq ι] in
/-- The power of a combination is the sum over the words. -/
theorem sum_smul_pow {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] (t : ι → R)
    (E : ι → A) (k : ℕ) :
    (∑ a, t a • E a) ^ k =
      ∑ f : Fin k → ι, (∏ i, t (f i)) • (List.ofFn fun i => E (f i)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ', ih, sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ => ι) _ _ fun x => ?_
    simp only [smul_mul_smul_comm, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, List.ofFn_succ, List.prod_cons]

/-- The Gaussian moments of the powers of a linear form. -/
theorem map_linearForm_pow (W : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] ℂ)
    (hW : ∀ e, W (monomial e 1) = ∏ a, (gaussMoment (e a) : ℂ)) (t : Fin 3 → ℂ) (k : ℕ) :
    W ((∑ a, t a • X a) ^ k) = gaussMoment k * (∑ a, t a ^ 2) ^ (k / 2) := by
  have stein : ∀ (a : Fin 3) (p : MvPolynomial (Fin 3) ℂ), W (X a * p) = W (pderiv a p) := by
    intro a p
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, map_add]
    | monomial e r =>
      have hr : ∀ (e : Fin 3 →₀ ℕ) (c : ℂ),
          W (monomial e c) = c * ∏ a, (gaussMoment (e a) : ℂ) := fun e c => by
        rw [← hW, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
      rw [X, monomial_mul, one_mul, pderiv_monomial, hr, hr, mul_assoc,
        ← mul_prod_erase _ _ (mem_univ a), ← mul_prod_erase _ _ (mem_univ a), ← mul_assoc,
        ← mul_assoc, ← mul_assoc]
      congr 1
      · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
        rcases h : e a with _ | n
        · simp [gaussMoment]
        · rw [show 1 + (n + 1) = n + 2 by ring, gaussMoment_add_two, Nat.add_sub_cancel]
          push_cast
          ring
      · exact prod_congr rfl fun b hb => by simp [(ne_of_mem_erase hb).symm]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simpa [gaussMoment] using hW 0
    | 1 =>
      simp only [_root_.pow_one, map_sum, map_smul]
      rw [sum_eq_zero fun a _ => ?_]
      · simp [gaussMoment]
      · rw [X, hW, prod_eq_zero (mem_univ a) (by simp [gaussMoment]), smul_zero]
    | k + 2 =>
      rw [_root_.pow_succ' _ (k + 1), sum_mul, map_sum]
      simp only [smul_mul_assoc, map_smul, stein, pderiv_pow, Nat.add_sub_cancel]
      have hd : ∀ a, pderiv a (∑ b, t b • X b : MvPolynomial (Fin 3) ℂ) = C (t a) := fun a => by
        simp [map_sum, pderiv_X, Pi.single_apply, smul_eq_C_mul, Finset.sum_ite_eq']
      simp only [hd]
      rw [sum_congr rfl (g := fun a => t a ^ 2 * ((k + 1 : ℕ) *
        W ((∑ b, t b • X b) ^ k))) fun a _ => ?_, ← sum_mul, ih k (by omega),
        gaussMoment_add_two, show (k + 2) / 2 = k / 2 + 1 by omega]
      · push_cast
        ring
      · rw [show ((k + 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * (∑ b, t b • X b) ^ k * C (t a) =
          C (((k + 1 : ℕ) : ℂ) * t a) * (∑ b, t b • X b) ^ k by
            rw [map_mul, map_natCast]; ring, ← smul_eq_C_mul, map_smul, smul_eq_mul, smul_eq_mul]
        ring

/-- **The trace of a symmetrised product in dimension `n`.** -/
theorem sum_perm_trace_spinMatrix (n : ℕ) {k : ℕ} (f : Fin k → Fin 3) :
    ∑ σ : Equiv.Perm (Fin k), Matrix.trace (List.ofFn fun i => spinMatrix n (f (σ i))).prod =
      (k ! : ℕ) * (orbitMoment (fun a => content f a) * (k + 1 : ℕ) *
        (weightPowerSum k).eval (n : ℂ)) := by
  set W : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] ℂ :=
    (basisMonomials (Fin 3) ℂ).constr ℂ fun e => ∏ a, (gaussMoment (e a) : ℂ) with hWdef
  have hW : ∀ e, W (monomial e 1) = ∏ a, (gaussMoment (e a) : ℂ) := fun e => by
    have h := (basisMonomials (Fin 3) ℂ).constr_basis ℂ
      (fun e => ∏ a, (gaussMoment (e a) : ℂ)) e
    rwa [coe_basisMonomials] at h
  set v : ℂ := (∑ i : Fin n, (weight n i : ℂ) ^ k) * (Complex.I / 2) ^ k / gaussMoment k
  have hval : ∀ g : Fin k → Fin 3,
      orbitMoment (fun a => content g a) * (k + 1 : ℕ) * (weightPowerSum k).eval (n : ℂ) =
        v * W (∏ i, X (g i)) := fun g => by
    have hk : ∑ a, content g a = k := by
      simp only [content, Finsupp.finsetSum_apply]
      rw [sum_comm]
      simp [Finsupp.single_apply]
    have hX : (∏ i, X (g i) : MvPolynomial (Fin 3) ℂ) = monomial (content g) 1 := by
      simp only [content, X, monomial_sum_one]
    have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
    rw [hX, hW, orbitMoment, hk, gaussMoment_add_two, eval_weightPowerSum, Nat.cast_prod,
      Nat.cast_mul]
    simp only [v]
    rcases eq_or_ne (gaussMoment k : ℂ) 0 with h | h
    · simp [h]
    · field_simp
  have h := sum_perm_eq_zero_of_forall
    (fun g : Fin k → Fin 3 => Matrix.trace (List.ofFn fun i => spinMatrix n (g i)).prod -
      orbitMoment (fun a => content g a) * (k + 1 : ℕ) * (weightPowerSum k).eval (n : ℂ))
    (fun t => by
      simp only [mul_sub, sum_sub_distrib, hval]
      rw [sub_eq_zero]
      calc ∑ g : Fin k → Fin 3, (∏ i, t (g i)) *
              Matrix.trace (List.ofFn fun i => spinMatrix n (g i)).prod
          = Matrix.trace ((∑ a, t a • spinMatrix n a) ^ k) := by
            rw [sum_smul_pow, Matrix.trace_sum]
            simp only [Matrix.trace_smul, smul_eq_mul]
        _ = v * W ((∑ a, t a • X a) ^ k) := by
            rw [trace_sum_smul_spinMatrix_pow, map_linearForm_pow W hW]
            rcases Nat.even_or_odd k with hk | hk
            · have := Nat.cast_ne_zero (R := ℂ).2 (gaussMoment_pos hk).ne'
              simp only [v]
              field_simp
            · simp [v, sum_weight_pow_of_odd n hk]
        _ = ∑ g : Fin k → Fin 3, (∏ i, t (g i)) * (v * W (∏ i, X (g i))) := by
            rw [sum_smul_pow, map_sum, mul_sum]
            simp only [map_smul, smul_eq_mul, List.prod_ofFn]
            exact sum_congr rfl fun g _ => by ring) f
  simp only [Function.comp_apply, sum_sub_distrib, sub_eq_zero] at h
  rw [h, sum_congr rfl (g := fun _ => orbitMoment (fun a => content f a) * (k + 1 : ℕ) *
    (weightPowerSum k).eval (n : ℂ)) fun σ _ => ?_, sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show content (f ∘ σ) = content f from
    Equiv.sum_comp σ fun i => Finsupp.single (f i) 1]

/-- **The trace functional on a product of variables:** for each colour the average over the
orders of the trace of the product of the spin matrices. -/
theorem spinTrace_prod {σ : Type*} [Fintype σ] (n k : σ → ℕ) (f : ∀ x, Fin (k x) → Fin 3) :
    spinTrace n (∏ x, ∏ i, X (x, f x i)) = ∏ x, ((k x) ! : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (k x)),
        Matrix.trace (List.ofFn fun i => spinMatrix (n x) (f x (π i))).prod := by
  classical
  set e : σ × Fin 3 →₀ ℕ := ∑ x, ∑ i, Finsupp.single (x, f x i) 1
  have he : ∀ x a, e (x, a) = content (f x) a := fun x a => by
    simp only [e, content, Finsupp.finsetSum_apply]
    rw [Fintype.sum_eq_single x fun y hy => sum_eq_zero fun i _ => by
      simp [Prod.ext_iff, hy.symm]]
    simp [Finsupp.single_apply, Prod.ext_iff]
  have hX : (∏ x, ∏ i, X (x, f x i) : MvPolynomial (σ × Fin 3) ℂ) = monomial e 1 := by
    simp only [e, X, monomial_sum_one]
  have hk : ∀ x, ∑ a, content (f x) a = k x := fun x => by
    simp only [content, Finsupp.finsetSum_apply]
    rw [sum_comm]
    simp [Finsupp.single_apply]
  rw [← eval_spinTracePolynomial, hX, spinTracePolynomial, LinearMap.comp_apply,
    LinearMap.comp_apply, orbitAverage_monomial, radialDerivative_monomial,
    powerSumSubstitution_monomial, one_mul, map_mul, eval_C, map_prod, Nat.cast_prod,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  rw [sum_perm_trace_spinMatrix, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (k x).factorial_ne_zero),
    radialExponent_apply, Polynomial.aeval_def, Polynomial.hom_eval₂,
    Polynomial.eval₂_eq_eval_map, eval_X]
  simp only [he, hk]
  congr 2
  ext i
  simp

end SlTwoTrace

end
