/-
The DAHA-Jones polynomial of type A_n of a coloured torus knot is unique and symmetric.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Parameters
import Canon.Lemmas.DAHA.TypeA.Stable.TorusExistence
import Canon.Lemmas.DAHA.TypeA.Stable.Triangular
import Canon.Lemmas.DAHA.TypeA.WeightComparison
import Canon.Lemmas.FurtherTheory.TorusWordValue

/-!
# Uniqueness of the DAHA-Jones polynomials on the weight lattice

## Main results

* `FurtherTheory.independentParameters_pow`: powers of independent parameters are independent.
* `FurtherTheory.eq_of_isWeightJonesPolynomial`: for independent parameters a torus knot and a colour
  have at most one DAHA-Jones polynomial of type `A_n`, whatever the word.
* `FurtherTheory.isWeightJonesPolynomial_swap`: the torus knots `(r, s)` and `(s, r)` have the same
  ones.
-/

noncomputable section

open DAHA.TypeA

namespace FurtherTheory

variable {K : Type*} [Field K] {n : ℕ} {u v : Kˣ} {r s : ℤ} {b : YoungDiagram} {F G : K}

/-- A power of the first of two independent parameters is independent of the second. -/
theorem independentParameters_pow (h : IndependentParameters u v) {k : ℕ} (hk : 0 < k) :
    IndependentParameters (u ^ k) v := by
  have h' := h.comp (fun p : ℤ × ℤ => ((k : ℤ) * p.1, p.2)) fun p p' hp => by
    simp only [Prod.mk.injEq] at hp
    exact Prod.ext (mul_left_cancel₀ (by exact_mod_cast hk.ne') hp.1) hp.2
  unfold IndependentParameters
  convert h' using 2 with p
  simp [zpow_mul]

/-- The product of the entries of the first column of a word of a torus knot. -/
theorem mul_eq_of_isTorusKnotWord {g : FreeGroup (Fin 2)} (hg : IsTorusKnotWord r s g) :
    (modularImage g).1 0 0 * (modularImage g).1 1 0 = r * s := by
  rcases hg with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  rw [neg_mul_neg]

/-- For independent parameters a torus knot and a colour have at most one DAHA-Jones polynomial of
type `A_n`: neither the word nor the sign of its column matters. -/
theorem eq_of_isWeightJonesPolynomial (hgen : IndependentParameters (u ^ (2 * (n + 1))) v)
    (hF : IsWeightJonesPolynomial n u v r s b F) (hG : IsWeightJonesPolynomial n u v r s b G) :
    F = G := by
  obtain ⟨P, g, hP, -, hg, rfl⟩ := hF
  obtain ⟨Q, h, hQ, -, hh, rfl⟩ := hG
  obtain rfl := hP.unique hgen hQ
  have hd := mem_degreePart_of_coeff fun _ h => hP.sum_eq_card h
  rw [weightQuotient_eq_smul_jonesValue hd g, weightQuotient_eq_smul_jonesValue hd h,
    mul_eq_of_isTorusKnotWord hg, mul_eq_of_isTorusKnotWord hh]
  exact congrArg (fun x => _ * (x / evalRho v P))
    (TorusWordValue.evaluation_word_eq (by rw [mul_one, sq]) hP.symmetric hg hh)

/-- A DAHA-Jones polynomial of `(r, s)` is one of `(s, r)`. -/
theorem isWeightJonesPolynomial_swap (hF : IsWeightJonesPolynomial n u v r s b F) :
    IsWeightJonesPolynomial n u v s r b F := by
  obtain ⟨P, g, hP, hne, hg, rfl⟩ := hF
  have hw : IsTorusKnotWord s r (swapLetters g * sigmaWord) := by
    have h0 := modularImage_swapLetters_mul g
    unfold IsTorusKnotWord at hg ⊢
    omega
  have hd := mem_degreePart_of_coeff fun _ h => hP.sum_eq_card h
  refine ⟨P, _, hP, hne, hw, ?_⟩
  rw [weightQuotient_eq_smul_jonesValue hd g, weightQuotient_eq_smul_jonesValue hd _,
    mul_eq_of_isTorusKnotWord hg, mul_eq_of_isTorusKnotWord hw, mul_comm s]
  exact congrArg (fun x => _ * (x / evalRho v P))
    (TorusWordValue.evaluation_word_swap (by rw [mul_one, sq]) hP.symmetric hw hg)

end FurtherTheory
