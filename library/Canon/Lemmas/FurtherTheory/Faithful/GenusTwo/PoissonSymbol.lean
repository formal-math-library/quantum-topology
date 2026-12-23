/-
Poisson brackets of quadratic symbols that are divisible by the square of the pairing.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Heisenberg
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LinearField
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SecondOrder

/-!
# Poisson brackets of invariant symbols

Let `q`, `q'`, `r` be matrices of quadratic polynomials, invariant under matrices that span all
matrices.  If the Poisson bracket of the symbols of `q` and `q'`, plus twice the pairing times the
symbol of `r`, is at the points of a dense set a multiple of the square of the pairing, then it is a
multiple of the third power of the pairing.

## Main results

* `FurtherTheory.Faithful.SecondOrder.exists_matrix_of_eval_eq`: the third factor is linear.
* `FurtherTheory.Faithful.SecondOrder.linearChange_bracket`: linear changes of the variables that
  preserve the pairing preserve the bracket.
* `FurtherTheory.Faithful.SecondOrder.exists_bracket_symbol_eq`
-/

open MvPolynomial Matrix

noncomputable section

namespace FurtherTheory.Faithful.SecondOrder

/-! ### Values -/

section Values

variable {σ : Type*}

theorem eval_evalRight (z β : σ → ℂ) (f : MvPolynomial (σ ⊕ σ) ℂ) :
    eval z (evalRight β f) = eval (Sum.elim z β) f := by
  have h : (aeval z).comp (evalRight β) = aeval (Sum.elim z β) := by
    refine algHom_ext fun x => ?_
    rcases x with a | a
    · simp [evalRight_inl]
    · simp [evalRight_inr]
  exact DFunLike.congr_fun h f

/-- Polynomials in two sets of variables with the same values are equal. -/
theorem funext_sumElim {f g : MvPolynomial (σ ⊕ σ) ℂ}
    (h : ∀ z β : σ → ℂ, eval (Sum.elim z β) f = eval (Sum.elim z β) g) : f = g :=
  MvPolynomial.funext fun v => by
    rw [← Sum.elim_comp_inl_inr v]
    exact h _ _

variable [Fintype σ]

theorem eval_pairing (z β : σ → ℂ) : eval (Sum.elim z β) (pairing σ) = β ⬝ᵥ z := by
  simp [pairing, dotProduct, mul_comm]

theorem eval_symbol (q : σ → σ → MvPolynomial σ ℂ) (z β : σ → ℂ) :
    eval (Sum.elim z β) (symbol q) = ∑ a, ∑ b, eval z (q a b) * (β a * β b) := by
  rw [← eval_evalRight, evalRight_symbol]
  simp

theorem evalRight_pderiv_inr_symbol (q : σ → σ → MvPolynomial σ ℂ) (β : σ → ℂ) (e : σ) :
    evalRight β (pderiv (.inr e) (symbol q)) = ∑ b, (q e b + q b e) * C (β b) := by
  classical
  have h : ∀ a b, evalRight β (pderiv (.inr e) (rename Sum.inl (q a b) *
      (X (.inr a) * X (.inr b)))) =
        (if a = e then q e b * C (β b) else 0) + if b = e then q a e * C (β a) else 0 :=
    fun a b => by
      rw [pderiv_mul, pderiv_inr_rename, pderiv_mul, pderiv_X, pderiv_X]
      by_cases h1 : a = e <;> by_cases h2 : b = e <;>
        simp [h1, h2, evalRight_rename, evalRight_inr]
      ring
  simp only [symbol, map_sum, h, Finset.sum_add_distrib, add_mul]
  rw [Finset.sum_comm]
  simp

/-- The bracket of the symbols of matrices of quadratic polynomials is cubic in the first
variables. -/
theorem isHomogeneous_evalRight_bracket {q q' : σ → σ → MvPolynomial σ ℂ}
    (hq : ∀ a b, (q a b).IsHomogeneous 2) (hq' : ∀ a b, (q' a b).IsHomogeneous 2) (β : σ → ℂ) :
    (evalRight β (bracket (symbol q) (symbol q'))).IsHomogeneous 3 := by
  have h1 : ∀ {q : σ → σ → MvPolynomial σ ℂ}, (∀ a b, (q a b).IsHomogeneous 2) → ∀ e,
      (evalRight β (pderiv (.inr e) (symbol q))).IsHomogeneous 2 := fun {q} hq e => by
    rw [evalRight_pderiv_inr_symbol]
    exact IsHomogeneous.sum _ _ _ fun b _ => ((hq e b).add (hq b e)).mul (isHomogeneous_C σ (β b))
  have h2 : ∀ {q : σ → σ → MvPolynomial σ ℂ}, (∀ a b, (q a b).IsHomogeneous 2) → ∀ e,
      (evalRight β (pderiv (.inl e) (symbol q))).IsHomogeneous 1 := fun {q} hq e => by
    rw [pderiv_inl_symbol, evalRight_symbol]
    refine IsHomogeneous.sum _ _ _ fun a _ => IsHomogeneous.sum _ _ _ fun b _ => ?_
    rw [← C_mul]
    exact ((hq a b).pderiv (i := e)).mul (isHomogeneous_C σ (β a * β b))
  simp only [bracket, map_sum, map_sub, map_mul]
  exact IsHomogeneous.sum _ _ _ fun a _ => ((h1 hq a).mul (h2 hq' a)).sub ((h2 hq a).mul (h1 hq' a))

end Values

/-! ### The third factor -/

/-- A polynomial that is cubic in the first variables and, at the points of a dense set, the square
of the pairing times a linear form in the second variables: this form depends linearly on the
point. -/
theorem exists_matrix_of_eval_eq {m : ℕ} (hm : 1 < m) {T : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hT : ∀ β, (evalRight β T).IsHomogeneous 3) {R : MvPolynomial (Fin m) ℂ} (hR : R ≠ 0)
    (h : ∀ z, eval z R ≠ 0 → ∃ w : Fin m → ℂ, ∀ β : Fin m → ℂ,
      eval (Sum.elim z β) T = (β ⬝ᵥ z) ^ 2 * (β ⬝ᵥ w)) :
    ∃ B : Matrix (Fin m) (Fin m) ℂ, ∀ z β,
      eval (Sum.elim z β) T = (β ⬝ᵥ z) ^ 2 * (β ⬝ᵥ B *ᵥ z) := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  have hL : ∀ j : Fin m, ∃ L : MvPolynomial (Fin m) ℂ, L.IsHomogeneous 1 ∧
      evalRight (Pi.single j 1) T = X j ^ 2 * L := by
    intro j
    obtain ⟨i, hij⟩ := exists_ne j
    have key : evalRight (Pi.single j 1) T * X i ^ 3 =
        X j ^ 2 * (C (1 / 2) * X i * (evalRight (Pi.single i 1 + Pi.single j 1) T -
          evalRight (Pi.single i 1 - Pi.single j 1) T) -
            2 * X j * evalRight (Pi.single i 1) T - X i * evalRight (Pi.single j 1) T) := by
      refine eq_of_eval_eq hR fun z hz => ?_
      obtain ⟨w, hw⟩ := h z hz
      simp only [map_mul, map_sub, map_pow, eval_X, eval_C, eval_evalRight, hw, add_dotProduct,
        sub_dotProduct, single_dotProduct, map_ofNat]
      ring
    obtain ⟨L, hL⟩ : X j ^ 2 ∣ evalRight (Pi.single j 1) T :=
      X_prime.pow_dvd_of_dvd_mul_right 2
        (fun h0 => hij.symm (X_dvd_X.1 (X_prime.dvd_of_dvd_pow h0))) ⟨_, key⟩
    exact ⟨L, isHomogeneous_of_X_pow_mul (i := j) (l := 2) (hL ▸ hT _), hL⟩
  choose L hL hLT using hL
  choose b hb using fun j => exists_eq_sum_of_isHomogeneous_one (hL j)
  refine ⟨Matrix.of b, fun z β => ?_⟩
  have hprod : ∏ j, (X j : MvPolynomial (Fin m) ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => X_ne_zero j
  have e : evalRight β T = (∑ j, C (β j) * X j) ^ 2 * ∑ j, C (β j) * L j :=
    eq_of_eval_eq (mul_ne_zero hR hprod) fun z hz => by
      rw [map_mul] at hz
      obtain ⟨w, hw⟩ := h z (left_ne_zero_of_mul hz)
      have hzj : ∀ j, z j ≠ 0 := fun j hj => right_ne_zero_of_mul hz (by
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [eval_X, hj]))
      have hwj : ∀ j, eval z (L j) = w j := fun j => by
        have h1 := congrArg (eval z) (hLT j)
        rw [eval_evalRight, hw, single_dotProduct, single_dotProduct, map_mul, map_pow, eval_X,
          one_mul, one_mul] at h1
        exact (mul_left_cancel₀ (pow_ne_zero 2 (hzj j)) h1).symm
      rw [eval_evalRight, hw]
      simp [hwj, dotProduct]
  rw [← eval_evalRight, e]
  simp [hb, dotProduct, mulVec]

/-! ### Linear changes of the variables -/

/-- The chain rule for polynomials. -/
theorem pderiv_aeval {σ τ : Type*} [Fintype σ] (u : σ → MvPolynomial τ ℂ) (x : τ)
    (f : MvPolynomial σ ℂ) :
    pderiv x (aeval u f) = ∑ y, aeval u (pderiv y f) * pderiv x (u y) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h : ∀ y, aeval u (pderiv y (p * X i)) * pderiv x (u y) =
        aeval u (pderiv y p) * pderiv x (u y) * u i +
          if i = y then aeval u p * pderiv x (u i) else 0 := fun y => by
      rw [pderiv_mul, pderiv_X]
      by_cases hy : i = y
      · subst hy
        simp
        ring
      · simp [hy]
        ring
    simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [map_mul, pderiv_mul, hp, aeval_X]
    simp

section LinearChange

variable {σ : Type*} [Fintype σ] {A A' : Matrix σ σ ℂ}

/-- The linear change of the first variables by `A` and of the second ones by the transpose of
`A'`. -/
def linearChange (A A' : Matrix σ σ ℂ) :
    MvPolynomial (σ ⊕ σ) ℂ →ₐ[ℂ] MvPolynomial (σ ⊕ σ) ℂ :=
  aeval (Sum.elim (fun a => ∑ b, C (A a b) * X (.inl b)) fun a => ∑ b, C (A' b a) * X (.inr b))

theorem eval_linearChange (A A' : Matrix σ σ ℂ) (z β : σ → ℂ) (f : MvPolynomial (σ ⊕ σ) ℂ) :
    eval (Sum.elim z β) (linearChange A A' f) = eval (Sum.elim (A *ᵥ z) (β ᵥ* A')) f := by
  have h : (aeval (Sum.elim z β)).comp (linearChange A A') =
      aeval (Sum.elim (A *ᵥ z) (β ᵥ* A')) := by
    refine algHom_ext fun x => ?_
    rcases x with a | a
    · simp [linearChange, mulVec, dotProduct]
    · simp [linearChange, vecMul, dotProduct, mul_comm]
  exact DFunLike.congr_fun h f

theorem linearChange_pairing [DecidableEq σ] (h : A' * A = 1) :
    linearChange A A' (pairing σ) = pairing σ :=
  funext_sumElim fun z β => by
    rw [eval_linearChange, eval_pairing, eval_pairing, dotProduct_mulVec, vecMul_vecMul, h,
      vecMul_one]

/-- The symbol of an invariant matrix is invariant. -/
theorem linearChange_symbol [DecidableEq σ] (h : A' * A = 1) {q : σ → σ → MvPolynomial σ ℂ}
    (hq : ∀ a b z, eval (A *ᵥ z) (q a b) = ∑ a', ∑ b', A a a' * A b b' * eval z (q a' b')) :
    linearChange A A' (symbol q) = symbol q := by
  have hs : ∀ z β : σ → ℂ, eval (Sum.elim z β) (symbol q) =
      β ⬝ᵥ (Matrix.of fun a b => eval z (q a b)) *ᵥ β := fun z β => by
    rw [eval_symbol]
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine funext_sumElim fun z β => ?_
  have hM : (Matrix.of fun a b => eval (A *ᵥ z) (q a b)) =
      A * (Matrix.of fun a b => eval z (q a b)) * Aᵀ := by
    ext a b
    rw [of_apply, hq, mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a' _ => by rw [of_apply, transpose_apply]; ring
  rw [eval_linearChange, hs, hs, hM, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose,
    dotProduct_mulVec, vecMul_vecMul, h, vecMul_one]

/-- Linear changes that preserve the pairing preserve the Poisson bracket. -/
theorem linearChange_bracket [DecidableEq σ] (h : A * A' = 1) (f g : MvPolynomial (σ ⊕ σ) ℂ) :
    linearChange A A' (bracket f g) = bracket (linearChange A A' f) (linearChange A A' g) := by
  have hr : ∀ f a, pderiv (.inr a) (linearChange A A' f) =
      (A'.map C *ᵥ fun b => linearChange A A' (pderiv (.inr b) f)) a := fun f a => by
    rw [linearChange, pderiv_aeval, Fintype.sum_sum_type]
    simp [pderiv_X, Pi.single_apply, mulVec, dotProduct, mul_comm]
  have hl : ∀ f a, pderiv (.inl a) (linearChange A A' f) =
      ((fun b => linearChange A A' (pderiv (.inl b) f)) ᵥ* A.map C) a := fun f a => by
    rw [linearChange, pderiv_aeval, Fintype.sum_sum_type]
    simp [pderiv_X, Pi.single_apply, vecMul, dotProduct, mul_comm]
  have hC : A.map C * A'.map C = (1 : Matrix σ σ (MvPolynomial (σ ⊕ σ) ℂ)) := by
    rw [← Matrix.map_mul, h, Matrix.map_one _ C_0 C_1]
  have key : ∀ F G : σ → MvPolynomial (σ ⊕ σ) ℂ,
      ∑ a, (A'.map C *ᵥ F) a * (G ᵥ* A.map C) a = ∑ a, F a * G a := fun F G => by
    change (A'.map C *ᵥ F) ⬝ᵥ (G ᵥ* A.map C) = F ⬝ᵥ G
    rw [dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, hC, one_mulVec, dotProduct_comm]
  simp only [bracket, hr, hl, map_sum, map_sub, map_mul, Finset.sum_sub_distrib]
  rw [key]
  congr 1
  simp only [mul_comm ((_ ᵥ* _) _)]
  rw [key]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end LinearChange

/-! ### Invariant symbols -/

/-- If the bracket of the symbols of `q` and `q'` plus twice the pairing times the symbol of `r` is,
for `z` in a dense set, the square of the pairing times a linear form in the second variables, and
`q`, `q'`, `r` are invariant under matrices that span all matrices, then it is a multiple of the
third power of the pairing. -/
theorem exists_bracket_symbol_eq {m : ℕ} (hm : 1 < m)
    {q q' r : Fin m → Fin m → MvPolynomial (Fin m) ℂ} (hq : ∀ a b, (q a b).IsHomogeneous 2)
    (hq' : ∀ a b, (q' a b).IsHomogeneous 2) (hr : ∀ a b, (r a b).IsHomogeneous 2)
    {R : MvPolynomial (Fin m) ℂ} (hR : R ≠ 0)
    (h : ∀ z, eval z R ≠ 0 → ∃ w : Fin m → ℂ, ∀ β : Fin m → ℂ,
      eval (Sum.elim z β) (bracket (symbol q) (symbol q') + 2 • (symbol r * pairing (Fin m))) =
        (β ⬝ᵥ z) ^ 2 * (β ⬝ᵥ w))
    {ι : Type*} {A : ι → Matrix (Fin m) (Fin m) ℂ} (hA : ∀ χ, IsUnit (A χ))
    (hspan : Submodule.span ℂ (Set.range A) = ⊤)
    (hAq : ∀ χ a b z, eval (A χ *ᵥ z) (q a b) =
      ∑ a', ∑ b', A χ a a' * A χ b b' * eval z (q a' b'))
    (hAq' : ∀ χ a b z, eval (A χ *ᵥ z) (q' a b) =
      ∑ a', ∑ b', A χ a a' * A χ b b' * eval z (q' a' b'))
    (hAr : ∀ χ a b z, eval (A χ *ᵥ z) (r a b) =
      ∑ a', ∑ b', A χ a a' * A χ b b' * eval z (r a' b')) :
    ∃ c : ℂ, bracket (symbol q) (symbol q') =
      -(2 • (symbol r * pairing (Fin m))) + c • pairing (Fin m) ^ 3 := by
  have hhom : ∀ β, (evalRight β (symbol r * pairing (Fin m))).IsHomogeneous 3 := fun β => by
    rw [map_mul, evalRight_symbol, evalRight_pairing]
    refine IsHomogeneous.mul (m := 2) (n := 1)
      (IsHomogeneous.sum _ _ _ fun a _ => IsHomogeneous.sum _ _ _ fun b _ => ?_)
      (IsHomogeneous.sum _ _ _ fun a _ => ?_)
    · rw [← C_mul]
      exact (hr a b).mul (isHomogeneous_C _ (β a * β b))
    · rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C _ (β a)).mul (isHomogeneous_X ℂ a)
  obtain ⟨B, hB⟩ := exists_matrix_of_eval_eq hm (fun β => by
    rw [map_add, two_smul, map_add]
    exact (isHomogeneous_evalRight_bracket hq hq' β).add ((hhom β).add (hhom β))) hR h
  have hcomm : ∀ χ, B * A χ = A χ * B := fun χ => by
    have hdet := (isUnit_iff_isUnit_det _).1 (hA χ)
    have h1 := mul_nonsing_inv _ hdet
    have h2 := nonsing_inv_mul _ hdet
    have h3 : linearChange (A χ) (A χ)⁻¹
        (bracket (symbol q) (symbol q') + 2 • (symbol r * pairing (Fin m))) =
          bracket (symbol q) (symbol q') + 2 • (symbol r * pairing (Fin m)) := by
      rw [map_add, map_nsmul, map_mul, linearChange_bracket h1, linearChange_symbol h2 (hAq χ),
        linearChange_symbol h2 (hAq' χ), linearChange_symbol h2 (hAr χ), linearChange_pairing h2]
    have h4 : ∀ z β : Fin m → ℂ, β ⬝ᵥ z ≠ 0 → β ⬝ᵥ ((A χ)⁻¹ * B * A χ) *ᵥ z = β ⬝ᵥ B *ᵥ z :=
      fun z β hz => by
        have h5 := congrArg (eval (Sum.elim z β)) h3
        rw [eval_linearChange, hB, hB, dotProduct_mulVec, vecMul_vecMul, h2, vecMul_one] at h5
        rw [← mul_left_cancel₀ (pow_ne_zero 2 hz) h5, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec]
    have h5 : (A χ)⁻¹ * B * A χ = B := by
      have hii : ∀ i, ((A χ)⁻¹ * B * A χ) i i = B i i := fun i => by
        simpa using h4 (Pi.single i 1) (Pi.single i 1) (by simp)
      ext i j
      by_cases hij : i = j
      · rw [← hij, hii]
      · have h6 := h4 (Pi.single i 1 + Pi.single j 1) (Pi.single i 1) (by simp [hij])
        simpa [mulVec_add, hii] using h6
    rw [← h5, ← mul_assoc, ← mul_assoc, h1, one_mul, h5]
  obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_span hspan hcomm
  refine ⟨c, ?_⟩
  rw [← sub_eq_iff_eq_add', sub_neg_eq_add]
  refine funext_sumElim fun z β => ?_
  rw [hB, smul_eval, map_pow, eval_pairing]
  simp [smul_mulVec]
  ring

end FurtherTheory.Faithful.SecondOrder
