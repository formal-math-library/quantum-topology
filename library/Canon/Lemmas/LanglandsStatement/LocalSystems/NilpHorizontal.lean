import Canon.Lemmas.ClassicalLanglands.Differential.Constants
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Invariant functions of horizontal sections

In a local frame a horizontal section of a bundle with connection is a vector of functions whose
differentials are given by the connection matrices applied to it. A polynomial on the fibre that
the connection matrices annihilate therefore takes a constant value on such a section. For the
coadjoint bundle of a local system this makes nilpotency of a horizontal section a condition at
any one point of the curve.

## Main results

* `MvPolynomial.derivation_aeval`: the chain rule for a derivation and several variables.
* `MvPolynomial.derivation_aeval_eq_zero_of_horizontal`: an invariant polynomial of a horizontal
  vector has zero differential.
* `MvPolynomial.aeval_eq_algebraMap_of_horizontal`: on a domain with a rational point its value is
  the constant taken at that point.
-/

open scoped BigOperators

namespace MvPolynomial

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
  [Module R M] {σ : Type*} [Fintype σ]

/-- The chain rule: a derivation of `A` on the value of a polynomial at `s`. -/
theorem derivation_aeval (D : Derivation R A M) (s : σ → A) (f : MvPolynomial σ R) :
    D (aeval s f) = ∑ i, aeval s (pderiv i f) • D (s i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, Finset.smul_sum, smul_smul, map_add,
      pderiv_X, add_smul, Finset.sum_add_distrib, smul_eq_mul, mul_comm (aeval s _) (s j)]
    rw [add_comm]
    congr 1
    simp [Pi.single_apply, apply_ite (aeval s), ite_smul, mul_comm]

/-- A polynomial killed by the linear vector fields of the connection matrices `L` has zero
differential on a vector `s` with `ds = (∑ a, L a ⊗ ω a) s`. -/
theorem derivation_aeval_eq_zero_of_horizontal (D : Derivation R A M) {α : Type*} [Fintype α]
    (L : α → Matrix σ σ R) (ω : α → M) (s : σ → A)
    (hs : ∀ i, D (s i) = ∑ a, (∑ j, L a i j • s j) • ω a) (f : MvPolynomial σ R)
    (hf : ∀ a, ∑ i, pderiv i f * ∑ j, C (L a i j) * X j = 0) : D (aeval s f) = 0 := by
  rw [derivation_aeval]
  simp only [hs, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_smul]
  have : (∑ i, aeval s (pderiv i f) * ∑ j, L a i j • s j) = 0 := by
    simpa [Algebra.smul_def] using congrArg (aeval s) (hf a)
  rw [this, zero_smul]

section Constant

variable {k B : Type*} [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]

/-- On a domain over a field of characteristic zero with a rational point, an element with zero
differential is the constant given by its value at that point. -/
theorem eq_algebraMap_of_D_eq_zero (φ : B →ₐ[k] k) {x : B} (hx : KaehlerDifferential.D k B x = 0) :
    x = algebraMap k B (φ x) := by
  let L := FractionRing B
  have hL : KaehlerDifferential.D k L (algebraMap B L x) = 0 := by
    rw [← KaehlerDifferential.map_D k k B L x, hx, map_zero]
  have halg : IsAlgebraic k x :=
    (isAlgebraic_algebraMap_iff (IsFractionRing.injective B L)).1
      (KaehlerDifferential.isAlgebraic_of_D_eq_zero hL)
  have hroot : (minpoly k x).IsRoot (φ x) := by
    rw [Polynomial.IsRoot.def, ← Polynomial.coe_aeval_eq_eval, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  have hdeg := Polynomial.degree_eq_one_of_irreducible_of_root
    (minpoly.irreducible halg.isIntegral) hroot
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x hdeg
  rw [← hc, φ.commutes]
  rfl

variable {α : Type*} [Fintype α]

/-- An invariant polynomial takes on a horizontal vector the constant value it has at a rational
point. -/
theorem aeval_eq_algebraMap_of_horizontal (φ : B →ₐ[k] k) (L : α → Matrix σ σ k)
    (ω : α → KaehlerDifferential k B) (s : σ → B)
    (hs : ∀ i, KaehlerDifferential.D k B (s i) = ∑ a, (∑ j, L a i j • s j) • ω a)
    (f : MvPolynomial σ k) (hf : ∀ a, ∑ i, pderiv i f * ∑ j, C (L a i j) * X j = 0) :
    aeval s f = algebraMap k B (aeval (fun i => φ (s i)) f) := by
  rw [eq_algebraMap_of_D_eq_zero φ (derivation_aeval_eq_zero_of_horizontal _ L ω s hs f hf),
    ← AlgHom.comp_apply φ (aeval s), comp_aeval]

/-- An invariant polynomial vanishing at one rational point of a horizontal vector vanishes on it
identically, hence at every point. -/
theorem aeval_eq_zero_of_horizontal (φ : B →ₐ[k] k) (L : α → Matrix σ σ k)
    (ω : α → KaehlerDifferential k B) (s : σ → B)
    (hs : ∀ i, KaehlerDifferential.D k B (s i) = ∑ a, (∑ j, L a i j • s j) • ω a)
    (f : MvPolynomial σ k) (hf : ∀ a, ∑ i, pderiv i f * ∑ j, C (L a i j) * X j = 0)
    (h₀ : aeval (fun i => φ (s i)) f = 0) : aeval s f = 0 := by
  rw [aeval_eq_algebraMap_of_horizontal φ L ω s hs f hf, h₀, map_zero]

end Constant

end MvPolynomial
