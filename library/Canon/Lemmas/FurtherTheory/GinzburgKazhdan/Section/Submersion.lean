/-
Divisibility of polynomial functions along a polynomial map with an invertible differential.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Jacobian
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.PolynomialMap
import Canon.Lemmas.InvariantTheory.Restriction.ZeroLocus

/-!
# Polynomial maps with an invertible differential

Let `F` be a polynomial map from an affine space to a vector space whose differential at the origin
carries the coordinate vectors to a basis.  If a polynomial function vanishes at all values of `F`
that are zeros of a prime `p`, and `p` vanishes at the value at the origin, then `p` divides it.

## Main results

* `FurtherTheory.KostantSection.eval_zero_pderiv_eq`: a partial derivative is a first order term.
* `FurtherTheory.KostantSection.dvd_of_isPolynomialMap`: divisibility.
-/

noncomputable section

open Module MvPolynomial

namespace FurtherTheory.KostantSection

/-- A polynomial function in one variable is a polynomial. -/
theorem exists_polynomial_eval_eq {k : Type*} [Field k] {ψ : k → k}
    (hψ : ψ ∈ polynomialFunctions k k) : ∃ Q : Polynomial k, ∀ t, ψ t = Q.eval t := by
  induction hψ using Algebra.adjoin_induction with
  | mem ψ hψ =>
    obtain ⟨l, rfl⟩ := hψ
    refine ⟨Polynomial.C (l 1) * Polynomial.X, fun t ↦ ?_⟩
    rw [Polynomial.eval_C_mul, Polynomial.eval_X, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul,
      mul_one]
  | algebraMap c => exact ⟨Polynomial.C c, fun t ↦ (Polynomial.eval_C).symm⟩
  | add φ ψ _ _ hφ hψ =>
    obtain ⟨P, hP⟩ := hφ
    obtain ⟨Q, hQ⟩ := hψ
    exact ⟨P + Q, fun t ↦ by rw [Polynomial.eval_add, ← hP, ← hQ]; rfl⟩
  | mul φ ψ _ _ hφ hψ =>
    obtain ⟨P, hP⟩ := hφ
    obtain ⟨Q, hQ⟩ := hψ
    exact ⟨P * Q, fun t ↦ by rw [Polynomial.eval_mul, ← hP, ← hQ]; rfl⟩

/-- The values on a coordinate axis. -/
theorem eval_aeval_single {k β : Type*} [CommRing k] [DecidableEq β] (j : β) (f : MvPolynomial β k)
    (t : k) : (aeval (Pi.single j Polynomial.X) f).eval t = eval (Pi.single j t) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algHom_C]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    rw [map_mul, aeval_X, Polynomial.eval_mul, hf, map_mul, eval_X]
    by_cases hi : i = j
    · subst hi
      simp
    · simp [hi]

/-- The partial derivative at the origin is the derivative along the coordinate axis. -/
theorem eval_derivative_aeval_single {k β : Type*} [CommRing k] [DecidableEq β] (j : β)
    (f : MvPolynomial β k) :
    (aeval (Pi.single j Polynomial.X) f).derivative.eval 0 = eval 0 (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algHom_C]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    have h0 : (aeval (Pi.single j Polynomial.X) f).eval 0 = eval 0 f := by
      rw [eval_aeval_single, Pi.single_zero]
    rw [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X]
    by_cases hi : i = j
    · subst hi
      simp [h0]
    · simp [hi]

/-- The partial derivative at the origin is the first order term along the coordinate axis. -/
theorem eval_zero_pderiv_eq {k β : Type*} [Field k] [Infinite k] [DecidableEq β] {j : β}
    {f : MvPolynomial β k} {c₀ c₁ : k} {ψ : k → k} (hψ : ψ ∈ polynomialFunctions k k)
    (h : ∀ t, eval (Pi.single j t) f = c₀ + t * c₁ + t ^ 2 * ψ t) : eval 0 (pderiv j f) = c₁ := by
  obtain ⟨Q, hQ⟩ := exists_polynomial_eval_eq hψ
  have h1 : aeval (Pi.single j Polynomial.X) f =
      Polynomial.C c₀ + Polynomial.X * Polynomial.C c₁ + Polynomial.X ^ 2 * Q :=
    Polynomial.funext fun t ↦ by
      rw [eval_aeval_single, h, hQ]
      simp [mul_comm t]
  rw [← eval_derivative_aeval_single, h1]
  simp

/-- **Divisibility along a polynomial map** whose differential at the origin carries the coordinate
vectors to a basis. -/
theorem dvd_of_isPolynomialMap {k L β : Type*} [Field k] [IsAlgClosed k] [AddCommGroup L]
    [Module k L] [Fintype β] [DecidableEq β] (B : Basis β k L) {F : (β → k) → L}
    (hF : IsPolynomialMap k F) (hF1 : ∀ w, ∃ ψ : k → L, IsPolynomialMap k ψ ∧
      ∀ t, F (Pi.single w t) = F 0 + t • B w + t ^ 2 • ψ t)
    {p a : polynomialFunctions k L} (hp : Prime p) (h₀ : p.1 (F 0) = 0)
    (h : ∀ c, p.1 (F c) = 0 → a.1 (F c) = 0) : p ∣ a := by
  have := IsAlgClosed.instInfinite (K := k)
  choose Φ hΦ using fun i ↦ (Pi.basisFun k β).exists_polynomialFunctionHom_eq (hF (B.coord i))
  have hΦ' : ∀ i c, eval c (Φ i) = B.coord i (F c) := fun i c ↦ by
    rw [← congrFun (hΦ i) c, Basis.polynomialFunctionHom_apply]
    rfl
  have hval : ∀ (b : MvPolynomial β k) c, eval (fun i ↦ eval c (Φ i)) b =
      (B.polynomialFunctionEquiv b).1 (F c) := fun b c ↦ by
    rw [Basis.polynomialFunctionEquiv_apply, Basis.polynomialFunctionHom_apply]
    congr 2
    ext i
    rw [hΦ']
    rfl
  obtain ⟨p, rfl⟩ := B.polynomialFunctionEquiv.surjective p
  obtain ⟨a, rfl⟩ := B.polynomialFunctionEquiv.surjective a
  refine map_dvd B.polynomialFunctionEquiv (dvd_of_forall_eval_eq_zero (Equiv.refl β) (Φ := Φ)
    (z₀ := 0) ?_ ((MulEquiv.prime_iff B.polynomialFunctionEquiv).1 hp) ?_ ?_)
  · have h1 : (Matrix.of fun j i ↦ eval 0 (pderiv (Equiv.refl β j) (Φ i))) =
        (1 : Matrix β β k) := by
      ext j i
      obtain ⟨ψ, hψ, hψF⟩ := hF1 j
      rw [Matrix.of_apply, Equiv.refl_apply, eval_zero_pderiv_eq (hψ (B.coord i))
        (c₀ := B.coord i (F 0)) (c₁ := B.coord i (B j)) fun t ↦ by
          rw [hΦ', hψF, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]]
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · rw [hval]
    exact h₀
  · intro c hc
    rw [hval] at hc ⊢
    exact h c hc

end FurtherTheory.KostantSection
