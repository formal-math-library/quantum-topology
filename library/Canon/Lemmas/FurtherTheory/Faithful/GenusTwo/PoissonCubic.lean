/-
Cubic forms in the second variables and the bracket of two symbols.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PoissonSymbol

/-!
# The bracket of two symbols as a cubic form

The Poisson bracket of the symbols of two matrices `q`, `q'` of polynomials, plus twice the pairing
times the symbol of a matrix `r`, is a cubic form in the second variables.  If its second and third
derivatives at `b`, with `⟨b, z⟩ = 1`, vanish along the vectors orthogonal to `z`, it is the square
of the pairing times a linear form.

We also compute the first derivatives of this cubic form from two variations of `(z, b)` that
satisfy Hamilton's equations of the two symbols up to a remainder, and commute.

## Main results

* `FurtherTheory.Faithful.SecondOrder.exists_eval_eq_sq_mul`: the criterion.
* `FurtherTheory.Faithful.SecondOrder.eval_pderiv_inr_cubic`: the first derivatives.
* `FurtherTheory.Faithful.SecondOrder.sum_mul_derivation`: the remainder is a closed form.
-/

open MvPolynomial Matrix

noncomputable section

namespace FurtherTheory.Faithful.SecondOrder

section Derivation

variable {σ B : Type*} [Fintype σ] [CommRing B] [Algebra ℂ B]

/-- The chain rule for a derivation and a polynomial with constant coefficients. -/
theorem derivation_aeval (D : Derivation ℂ B B) (u : σ → B) (f : MvPolynomial σ ℂ) :
    D (aeval u f) = ∑ y, aeval u (pderiv y f) * D (u y) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h : ∀ y, aeval u (pderiv y (p * X i)) * D (u y) =
        u i * (aeval u (pderiv y p) * D (u y)) + if i = y then aeval u p * D (u i) else 0 :=
      fun y => by
        rw [pderiv_mul, pderiv_X]
        by_cases hy : i = y
        · subst hy
          simp
          ring
        · simp [hy]
          ring
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul]
    simp [add_comm]

variable {q : σ → σ → MvPolynomial σ ℂ} {z b c : σ → B} {μ : B}

/-- The variation of the covector is Hamilton's equation up to `n`, and `n` is closed. -/
theorem sum_mul_derivation (hq : ∀ a e, q a e = q e a) (hb : ∑ a, b a * z a = 1)
    (D : Derivation ℂ B B) (h : ∑ a, (c a * D (z a) +
      b a * D (∑ e, aeval z (q a e) * b e + μ * z a)) = 0) :
    ∑ a, (c a + (1 / 2 : ℂ) • aeval (Sum.elim z b) (pderiv (.inl a) (symbol q)) + μ * b a) *
      D (z a) = D (-(μ + (1 / 2 : ℂ) • aeval (Sum.elim z b) (symbol q))) := by
  set s := aeval (R := ℂ) (Sum.elim z b) with hs
  obtain ⟨k, hk, hk2⟩ : ∃ k : B, (∀ u : B, (1 / 2 : ℂ) • u = k * u) ∧ k * 2 = 1 :=
    ⟨algebraMap ℂ B (1 / 2), fun u => Algebra.smul_def _ _, by
      rw [← map_ofNat (algebraMap ℂ B), ← map_mul]
      norm_num⟩
  have hV : ∀ a, ∑ e, aeval z (q a e) * b e = k * s (pderiv (.inr a) (symbol q)) := fun a => by
    rw [pderiv_inr_symbol hq, map_nsmul, nsmul_eq_mul, ← mul_assoc]
    simp [hs, aeval_rename, hk2]
  have h2 := congrArg D (congrArg s (sum_inr_mul_pderiv_symbol hq))
  have h4 := derivation_aeval D (Sum.elim z b) (symbol q)
  rw [Fintype.sum_sum_type] at h4
  simp only [Sum.elim_inl, Sum.elim_inr, ← hs] at h4
  have hsX : ∀ a, s (X (.inr a)) = b a := fun a => by simp [hs]
  have hDk : D k = 0 := by
    rw [← mul_one k, ← hk, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero]
  simp only [map_sum, map_mul, hsX, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul, map_natCast,
    Finset.sum_add_distrib, Derivation.map_natCast, mul_zero, add_zero] at h2
  simp only [hV, hk, map_add, map_neg, Derivation.leibniz, hDk, smul_eq_mul, mul_zero, add_zero,
    mul_add, add_mul, Finset.sum_add_distrib] at h ⊢
  have e1 : ∑ a, b a * (k * D (s (pderiv (.inr a) (symbol q)))) =
      k * ∑ a, b a * D (s (pderiv (.inr a) (symbol q))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  have e2 : ∑ a, b a * (μ * D (z a)) = μ * ∑ a, b a * D (z a) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  have e3 : ∑ a, b a * (z a * D μ) = D μ := by
    simp only [← mul_assoc, ← Finset.sum_mul, hb, one_mul]
  simp only [mul_assoc, ← Finset.mul_sum] at h ⊢
  rw [e1, e2, e3] at h
  push_cast at h2
  linear_combination h - k * h2 - k * h4

end Derivation

section Cubic

variable {σ : Type*} [Fintype σ]

/-- The values of the derivatives of the symbol in the second variables. -/
theorem eval_pderiv_inr_symbol {q : σ → σ → MvPolynomial σ ℂ} (hq : ∀ a b, q a b = q b a)
    (z β : σ → ℂ) (a : σ) : eval (Sum.elim z β) (pderiv (.inr a) (symbol q)) =
      2 * ∑ e, eval z (q a e) * β e := by
  rw [pderiv_inr_symbol hq]
  simp [eval_rename]

/-- The values of the mixed derivatives of the symbol. -/
theorem eval_pderiv_inl_inr_symbol {q : σ → σ → MvPolynomial σ ℂ} (hq : ∀ a b, q a b = q b a)
    (z β : σ → ℂ) (d a : σ) :
    eval (Sum.elim z β) (pderiv (.inl d) (pderiv (.inr a) (symbol q))) =
      2 * ∑ e, eval z (pderiv d (q a e)) * β e := by
  rw [pderiv_inr_symbol hq, map_nsmul]
  simp [eval_rename, pderiv_inl_rename, pderiv_X_of_ne, mul_comm]

/-- **The first derivatives of the cubic form** of two commuting variations `(V, c)` and `(V', c')`
of `(z, b)`, in terms of the remainders of `c` and `c'` in Hamilton's equations. -/
theorem eval_pderiv_inr_cubic {q q' r : σ → σ → MvPolynomial σ ℂ}
    (hq2 : ∀ a e, (q a e).IsHomogeneous 2) (hq2' : ∀ a e, (q' a e).IsHomogeneous 2)
    (hq : ∀ a e, q a e = q e a) (hq' : ∀ a e, q' a e = q' e a) (hr : ∀ a e, r a e = r e a)
    {z b c c' V V' : σ → ℂ} {μ μ' l : ℂ} (hb : b ⬝ᵥ z = 1)
    (hV : ∀ d, V d = ∑ e, eval z (q d e) * b e + μ * z d)
    (hV' : ∀ d, V' d = ∑ e, eval z (q' d e) * b e + μ' * z d) (a : σ)
    (h : ∑ e, eval z (r a e) * b e +
        (∑ e, (∑ d, eval z (pderiv d (q' a e)) * V d) * b e + ∑ e, eval z (q' a e) * c e +
          μ' * V a) -
        (∑ e, (∑ d, eval z (pderiv d (q a e)) * V' d) * b e + ∑ e, eval z (q a e) * c' e +
          μ * V' a) = l * z a) :
    eval (Sum.elim z b)
        (pderiv (.inr a) (bracket (symbol q) (symbol q') + 2 • (symbol r * pairing σ))) =
      (4 * l + 2 * eval (Sum.elim z b) (symbol r)) * z a -
        4 * (∑ e, eval z (q' a e) *
            (c e + eval (Sum.elim z b) (pderiv (.inl e) (symbol q)) / 2 + μ * b e) -
          ∑ e, eval z (q a e) *
            (c' e + eval (Sum.elim z b) (pderiv (.inl e) (symbol q')) / 2 + μ' * b e)) := by
  set s := eval (Sum.elim z b) with hs
  have e3 : ∀ {q : σ → σ → MvPolynomial σ ℂ}, (∀ a e, q a e = q e a) → ∀ e,
      s (pderiv (.inr a) (pderiv (.inr e) (symbol q))) = 2 * eval z (q a e) := fun {q} hq e => by
    rw [pderiv_inr_inr_symbol hq, hs]
    simp [eval_rename]
  have hD : ∀ {q : σ → σ → MvPolynomial σ ℂ}, (∀ a e, (q a e).IsHomogeneous 2) →
      ∀ p : σ → ℂ, ∀ μ : ℂ, ∑ e, (∑ d, eval z (pderiv d (q a e)) * (p d + μ * z d)) * b e =
        ∑ d, (∑ e, eval z (pderiv d (q a e)) * b e) * p d + 2 * μ * ∑ e, eval z (q a e) * b e := by
    intro q hq p μ
    have h1 : ∀ e, ∑ d, eval z (pderiv d (q a e)) * z d = 2 * eval z (q a e) := fun e => by
      have := congrArg (eval z) (hq a e).sum_X_mul_pderiv
      simpa [mul_comm] using this
    have h2 : ∀ e, (∑ d, eval z (pderiv d (q a e)) * (p d + μ * z d)) * b e =
        (∑ d, eval z (pderiv d (q a e)) * b e * p d) + 2 * μ * (eval z (q a e) * b e) := fun e => by
      simp only [mul_add, Finset.sum_add_distrib, add_mul]
      have h3 : ∑ d, eval z (pderiv d (q a e)) * (μ * z d) = μ * (2 * eval z (q a e)) := by
        rw [← h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
      rw [h3, Finset.sum_mul]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun d _ => by ring) (by ring)
    simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  simp only [hV, hV', hD hq2, hD hq2'] at h
  have hbr : s (pderiv (.inr a) (bracket (symbol q) (symbol q'))) =
      4 * (∑ d, (∑ e, eval z (pderiv d (q' a e)) * b e) * ∑ e, eval z (q d e) * b e) -
      4 * (∑ d, (∑ e, eval z (pderiv d (q a e)) * b e) * ∑ e, eval z (q' d e) * b e) -
      2 * (∑ e, eval z (q' a e) * s (pderiv (.inl e) (symbol q))) +
      2 * ∑ e, eval z (q a e) * s (pderiv (.inl e) (symbol q')) := by
    simp only [bracket, map_sum, map_sub, pderiv_mul, map_add, map_mul, e3 hq, e3 hq',
      pderiv_pderiv_swap (Sum.inr a) (Sum.inl _)]
    simp only [hs, eval_pderiv_inr_symbol hq, eval_pderiv_inr_symbol hq',
      eval_pderiv_inl_inr_symbol hq, eval_pderiv_inl_inr_symbol hq']
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hsum : ∀ (q : σ → σ → MvPolynomial σ ℂ) (c g : σ → ℂ) (μ : ℂ),
      ∑ e, eval z (q a e) * (c e + g e / 2 + μ * b e) = ∑ e, eval z (q a e) * c e +
        (∑ e, eval z (q a e) * g e) / 2 + μ * ∑ e, eval z (q a e) * b e := fun q c g μ => by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [map_add, map_add, hbr, hsum q' c, hsum q c', map_nsmul, map_nsmul, pderiv_mul, map_add,
    map_mul, map_mul, pderiv_inr_pairing, hs, eval_pderiv_inr_symbol hr, eval_pairing, hb, eval_X,
    Sum.elim_inl, nsmul_eq_mul]
  push_cast
  linear_combination 4 * h

end Cubic

section Taylor

variable {σ : Type*}

/-- The derivation along a vector of the second variables. -/
def along (d : σ → ℂ) : Derivation ℂ (MvPolynomial (σ ⊕ σ) ℂ) (MvPolynomial (σ ⊕ σ) ℂ) :=
  mkDerivation ℂ (Sum.elim 0 fun a => C (d a))

/-- The derivatives of the second variables. -/
theorem along_inr (d : σ → ℂ) (a : σ) : along d (X (.inr a)) = C (d a) := by
  simp [along]

/-- The derivative of a polynomial in the first variables is zero. -/
theorem along_rename (d : σ → ℂ) (p : MvPolynomial σ ℂ) : along d (rename Sum.inl p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [along]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => rw [map_mul, Derivation.leibniz, hp, rename_X]; simp [along]

/-- The derivative of a constant is zero. -/
theorem along_C (d : σ → ℂ) (c : ℂ) : along d (C c) = 0 := by
  simp [along]

variable [Fintype σ]

/-- The derivation along a vector in partial derivatives. -/
theorem along_apply (d : σ → ℂ) (P : MvPolynomial (σ ⊕ σ) ℂ) :
    along d P = ∑ a, C (d a) * pderiv (.inr a) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [along]
  | add P Q hP hQ => simp only [map_add, hP, hQ, mul_add, Finset.sum_add_distrib]
  | mul_X P i hP =>
    have h : ∀ a, C (d a) * pderiv (.inr a) (P * X i) =
        X i * (C (d a) * pderiv (.inr a) P) + C (d a) * (P * (pderiv (.inr a) (X i))) :=
      fun a => by rw [pderiv_mul]; ring
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hP]
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [add_comm]
    refine congrArg₂ (· + ·) rfl ?_
    rcases i with i | i
    · simp [along, pderiv_X]
    · simp [along_inr, pderiv_X, Pi.single_apply, mul_comm]

/-- **Taylor's formula** for a product of a linear and a quadratic form in the second variables. -/
theorem eval_linear_mul_symbol (p : σ → MvPolynomial σ ℂ) (q : σ → σ → MvPolynomial σ ℂ)
    (z b d : σ → ℂ) (t : ℂ) :
    eval (Sum.elim z (t • b + d)) ((∑ a, rename Sum.inl (p a) * X (.inr a)) * symbol q) =
      t ^ 3 * eval (Sum.elim z b) ((∑ a, rename Sum.inl (p a) * X (.inr a)) * symbol q) +
      t ^ 2 * eval (Sum.elim z b)
        (along d ((∑ a, rename Sum.inl (p a) * X (.inr a)) * symbol q)) +
      t / 2 * eval (Sum.elim z b)
        (along d (along d ((∑ a, rename Sum.inl (p a) * X (.inr a)) * symbol q))) +
      1 / 6 * eval (Sum.elim z b)
        (along d (along d (along d ((∑ a, rename Sum.inl (p a) * X (.inr a)) * symbol q)))) := by
  simp only [symbol, Finset.sum_mul, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun f _ => ?_
  simp only [Derivation.leibniz, along_rename, along_inr, along_C, smul_eq_mul, map_add, map_mul,
    add_zero, zero_add, mul_zero, eval_X, eval_C, eval_rename, Sum.elim_inr, Sum.elim_comp_inl,
    Pi.add_apply, Pi.smul_apply]
  ring

variable (σ) in
/-- The cubic forms in the second variables. -/
def cubicForms : Submodule ℂ (MvPolynomial (σ ⊕ σ) ℂ) :=
  .span ℂ {P | ∃ (p : σ → MvPolynomial σ ℂ) (q : σ → σ → MvPolynomial σ ℂ),
    P = (∑ a, rename Sum.inl (p a) * X (.inr a)) * symbol q}

/-- **Taylor's formula** for a cubic form in the second variables. -/
theorem eval_of_mem_cubicForms {P : MvPolynomial (σ ⊕ σ) ℂ} (hP : P ∈ cubicForms σ)
    (z b d : σ → ℂ) (t : ℂ) : eval (Sum.elim z (t • b + d)) P =
      t ^ 3 * eval (Sum.elim z b) P + t ^ 2 * eval (Sum.elim z b) (along d P) +
      t / 2 * eval (Sum.elim z b) (along d (along d P)) +
      1 / 6 * eval (Sum.elim z b) (along d (along d (along d P))) := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨p, q, rfl⟩ := hP
    exact eval_linear_mul_symbol p q z b d t
  | zero => simp
  | add P Q _ _ hP hQ => simp only [map_add, hP, hQ]; ring
  | smul c P _ hP => simp only [Derivation.map_smul, smul_eval, hP]; ring

/-- The bracket of two symbols, with a multiple of the pairing, is a cubic form. -/
theorem bracket_add_mem_cubicForms {q q' : σ → σ → MvPolynomial σ ℂ} (hq : ∀ a e, q a e = q e a)
    (hq' : ∀ a e, q' a e = q' e a) (r : σ → σ → MvPolynomial σ ℂ) :
    bracket (symbol q) (symbol q') + 2 • (symbol r * pairing σ) ∈ cubicForms σ := by
  have h : ∀ (p : σ → MvPolynomial σ ℂ) (q : σ → σ → MvPolynomial σ ℂ),
      (∑ a, rename Sum.inl (p a) * X (.inr a)) * symbol q ∈ cubicForms σ :=
    fun p q => Submodule.subset_span ⟨p, q, rfl⟩
  refine add_mem (sum_mem fun d _ => sub_mem ?_ ?_) (nsmul_mem ?_ 2)
  · rw [pderiv_inr_symbol hq, pderiv_inl_symbol, smul_mul_assoc]
    exact nsmul_mem (h _ _) 2
  · rw [pderiv_inr_symbol hq', pderiv_inl_symbol, mul_smul_comm, mul_comm]
    exact nsmul_mem (h _ _) 2
  · rw [mul_comm, pairing]
    simpa only [rename_X] using h X r

/-- A cubic form whose second and third derivatives at `b` vanish along the vectors orthogonal to
`z` is the square of the pairing times a linear form. -/
theorem exists_eval_eq_sq_mul {P : MvPolynomial (σ ⊕ σ) ℂ} (hP : P ∈ cubicForms σ) {z b : σ → ℂ}
    (hb : b ⬝ᵥ z = 1) (h2 : ∀ d, d ⬝ᵥ z = 0 → eval (Sum.elim z b) (along d (along d P)) = 0)
    (h3 : ∀ d, d ⬝ᵥ z = 0 → eval (Sum.elim z b) (along d (along d (along d P))) = 0) :
    ∃ w : σ → ℂ, ∀ β, eval (Sum.elim z β) P = (β ⬝ᵥ z) ^ 2 * (β ⬝ᵥ w) := by
  refine ⟨fun a => eval (Sum.elim z b) (pderiv (.inr a) P) + (eval (Sum.elim z b) P -
    ∑ e, b e * eval (Sum.elim z b) (pderiv (.inr e) P)) * z a, fun β => ?_⟩
  have hd : (β - (β ⬝ᵥ z) • b) ⬝ᵥ z = 0 := by
    rw [sub_dotProduct, smul_dotProduct, hb, smul_eq_mul, mul_one, sub_self]
  have h := eval_of_mem_cubicForms hP z b (β - (β ⬝ᵥ z) • b) (β ⬝ᵥ z)
  have h4 : eval (Sum.elim z b) (along (β - (β ⬝ᵥ z) • b) P) =
      ∑ a, β a * eval (Sum.elim z b) (pderiv (.inr a) P) -
        (β ⬝ᵥ z) * ∑ e, b e * eval (Sum.elim z b) (pderiv (.inr e) P) := by
    rw [along_apply, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, eval_C, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h5 : ∀ c : ℂ, β ⬝ᵥ (fun a => eval (Sum.elim z b) (pderiv (.inr a) P) + c * z a) =
      ∑ a, β a * eval (Sum.elim z b) (pderiv (.inr a) P) + c * (β ⬝ᵥ z) := fun c => by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a _ => by ring)
  rw [add_sub_cancel, h2 _ hd, h3 _ hd, h4] at h
  rw [h, h5]
  ring

end Taylor

end FurtherTheory.Faithful.SecondOrder
