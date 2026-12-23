/-
The DAHA-Jones polynomials of A_n and those in the form of GL_N determine each other.
-/
import Canon.Lemmas.FurtherTheory.DAHA.WeightSuperpolynomial
import Canon.Lemmas.FurtherTheory.TorusWordValue

/-!
# The two forms of the DAHA-Jones polynomials

## Main result

* `FurtherTheory.isJonesPolynomial_iff_isWeightJonesPolynomial`: up to the power
  `q^(a b |μ|² / (2N))` the DAHA-Jones polynomials in the form of `GL_N` are those of `A_n`.
-/

open DAHA.TypeA

namespace FurtherTheory

/-- **The DAHA-Jones polynomials in the form of `GL_N` are those of `A_n`** up to a power of `q`.
Let `q = u^(2N)`, `N = n + 1`.  Then `F` is one of the torus knot `(a, b)` in the colour `μ` in the
form of `GL_N` exactly when `u^(a b |μ|²) F` is one of `A_n`. -/
theorem isJonesPolynomial_iff_isWeightJonesPolynomial {K : Type*} [Field K] {n : ℕ} {u v : Kˣ}
    {a b : ℤ} {μ : YoungDiagram} {F : K} :
    IsJonesPolynomial n (u ^ (n + 1)) v a b μ F ↔
      IsWeightJonesPolynomial n u v a b μ (((u ^ (a * b * (μ.card : ℤ) ^ 2) : Kˣ) : K) * F) := by
  refine ⟨isWeightJonesPolynomial_of_isJonesPolynomial, ?_⟩
  rintro ⟨P, g, hP, hne, hg, hF⟩
  rw [mul_comm 2, pow_mul] at hP
  have hc : IsCoprime a b := by
    have h := (modularImage g).2
    rw [Matrix.det_fin_two] at h
    rcases hg with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨(modularImage g).1 1 1, -(modularImage g).1 0 1, by rw [← h₁, ← h₂]; linarith⟩
    · refine ⟨-(modularImage g).1 1 1, (modularImage g).1 0 1, ?_⟩
      rw [h₁, h₂] at h
      linarith
  -- a word with the first column `(a, b)` itself
  obtain ⟨M, ha, hb⟩ := hc.exists_SL2_col 0
  obtain ⟨w, rfl⟩ := modularImage_surjective M
  refine ⟨P, w, hP, hne, ⟨ha, hb⟩, ?_⟩
  have he : (modularImage g).1 0 0 * (modularImage g).1 1 0 = a * b := by
    rcases hg with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    exact neg_mul_neg a b
  rw [weightQuotient_eq_smul_jonesValue (mem_degreePart_of_coeff fun _ h => hP.sum_eq_card h) g, he,
    mul_right_inj' (Units.ne_zero _)] at hF
  rw [← hF]
  exact congrArg (· / evalRho v P)
    (TorusWordValue.evaluation_word_eq (by rw [mul_one, sq]) hP.symmetric (Or.inl ⟨ha, hb⟩) hg)

end FurtherTheory
