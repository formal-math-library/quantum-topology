/-
Superpolynomials of torus knots and the DAHA-Jones polynomials on the weight lattice of A_n.
-/
import Canon.Lemmas.DAHA.TypeA.WeightComparison
import Canon.Lemmas.FurtherTheory.DAHA.ParameterMap
import Canon.Lemmas.FurtherTheory.DAHA.SuperpolynomialRanks
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Superpolynomials and the DAHA-Jones polynomials of `A_n`

On the weight lattice of `A_n` the parameter `q` has the root `u = q^(1/(2N))`, `N = n + 1`, which
changes with the rank.  The homomorphism `q^(1/2) ↦ u^N` carries the values in the form of `GL_N` to
those at `q = u^(2N)`, which are the values of `A_n` up to a power of `u`.

## Main results

* `FurtherTheory.isWeightJonesPolynomial_of_isJonesPolynomial`: the two forms.
* `FurtherTheory.exists_isWeightJonesPolynomial`: they have one tilde-normalisation.
* `FurtherTheory.exists_weight_superpolynomial`: one superpolynomial for both forms in every rank.
-/

noncomputable section

open DAHA.TypeA LaurentPolynomial MvPolynomial

namespace FurtherTheory

/-- The homomorphism that raises the first variable to a power. -/
theorem exists_powerHom {m : ℕ} (hm : 0 < m) :
    ∃ θ : FractionRing (MvPolynomial (Fin 2) ℚ) →+* FractionRing (MvPolynomial (Fin 2) ℚ),
      θ (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0) ^ m ∧
      θ (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1) := by
  have h := MvPolynomial.algebraicIndependent_polynomial_aeval_X (R := ℚ)
    ![(Polynomial.X : Polynomial ℚ) ^ m, Polynomial.X] fun i => by
      fin_cases i
      · exact (Polynomial.transcendental_X ℚ).pow hm
      · exact Polynomial.transcendental_X ℚ
  have hinj : Function.Injective ((algebraMap (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ))).comp (MvPolynomial.aeval fun i : Fin 2 =>
        Polynomial.aeval (X i : MvPolynomial (Fin 2) ℚ)
          (![(Polynomial.X : Polynomial ℚ) ^ m, Polynomial.X] i)).toRingHom) :=
    (IsFractionRing.injective _ _).comp (algebraicIndependent_iff_injective_aeval.1 h)
  exact ⟨IsFractionRing.lift hinj, by simp [IsFractionRing.lift_algebraMap],
    by simp [IsFractionRing.lift_algebraMap]⟩

/-- The DAHA-Jones polynomials of `A_n` from those in the form of `GL_N`, `q = u^(2N)`. -/
theorem isWeightJonesPolynomial_of_isJonesPolynomial {K : Type*} [Field K] {n : ℕ} {u v : Kˣ}
    {a b : ℤ} {μ : YoungDiagram} {F : K} (h : IsJonesPolynomial n (u ^ (n + 1)) v a b μ F) :
    IsWeightJonesPolynomial n u v a b μ (((u ^ (a * b * (μ.card : ℤ) ^ 2) : Kˣ) : K) * F) := by
  obtain ⟨P, g, hP, hne, hg, rfl⟩ := h
  refine ⟨P, g, by rwa [mul_comm 2, pow_mul], hne, Or.inl hg, ?_⟩
  rw [weightQuotient_eq_smul_jonesValue
    (mem_degreePart_of_coeff fun _ h => hP.sum_eq_card h) g, hg.1, hg.2]

variable {u v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
  (hu : (u : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
  (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))
include hu hv

/-- A DAHA-Jones polynomial in the form of `GL_N` and that of `A_n` have one tilde-normalisation. -/
theorem exists_isWeightJonesPolynomial {n : ℕ} {a b : ℤ} {μ : YoungDiagram}
    {F : FractionRing (MvPolynomial (Fin 2) ℚ)} {p : MvPolynomial (Fin 2) ℤ}
    (hF : IsJonesPolynomial n u v a b μ F) (hp : IsTildeNormalization u v 2 F p) :
    ∃ F, IsWeightJonesPolynomial n u v a b μ F ∧ IsTildeNormalization u v (2 * (n + 1)) F p := by
  obtain ⟨-, hind, h0, c, d, rfl⟩ := hp
  -- the values at `q^(1/2) = u^(n+1)`
  obtain ⟨θ, hθu, hθv⟩ := exists_powerHom n.succ_pos
  rw [← hu] at hθu
  rw [← hv] at hθv
  have hW := isWeightJonesPolynomial_of_isJonesPolynomial
    (ParameterMap.isJonesPolynomial_map (r := u ^ (n + 1)) (by simpa using hθu) hθv hF)
  refine ⟨_, hW, by omega, hind, h0, a * b * (μ.card : ℤ) ^ 2 + (n + 1) * c, d, ?_⟩
  have hmon : θ ((u ^ c * v ^ d : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
      FractionRing (MvPolynomial (Fin 2) ℚ)) =
        ((u ^ (((n : ℤ) + 1) * c) * v ^ d : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
          FractionRing (MvPolynomial (Fin 2) ℚ)) := by
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hθu, hθv, zpow_mul]
    norm_cast
  have hval : θ (eval₂ (Int.castRingHom _) ![((u ^ 2 : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
        FractionRing (MvPolynomial (Fin 2) ℚ)), (v : _) ^ 2] p) =
      eval₂ (Int.castRingHom _) ![((u ^ (2 * (n + 1)) : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
        FractionRing (MvPolynomial (Fin 2) ℚ)), (v : _) ^ 2] p := by
    refine RingHom.congr_fun (f := θ.comp (eval₂Hom _ _)) (g := eval₂Hom _ _) ?_ p
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
    fin_cases i
    · simp [hθu, ← pow_mul, mul_comm]
    · simp [hθv]
  rw [map_mul, hmon, hval, ← mul_assoc, ← Units.val_mul, ← mul_assoc, ← zpow_add]

/-- **The superpolynomial of a coloured torus knot gives the tilde-normalised DAHA-Jones polynomials
of `A_n`** in every rank `n` that admits the colour. -/
theorem exists_weight_superpolynomial {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hcop : m.Coprime k)
    (μ : YoungDiagram) :
    ∃ (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))) (J : ℕ → MvPolynomial (Fin 2) ℤ),
      (((HD.coeff 0).coeff 0).coeff 0 = 1 ∧ ∀ j : ℤ, j < 0 → (HD.coeff 0).coeff j = 0) ∧
      ∀ n, μ.colLen 0 ≤ n + 1 →
        MvPolynomial.coeff 0 (J n) = 1 ∧ HD.eval (-T ((n : ℤ) + 1)) = qtToLaurent (J n) ∧
        (∃ F, IsJonesPolynomial n u v m k μ F ∧ IsTildeNormalization u v 2 F (J n)) ∧
        ∃ F, IsWeightJonesPolynomial n u v m k μ F ∧
          IsTildeNormalization u v (2 * (n + 1)) F (J n) := by
  obtain ⟨HD, J, hHD, h⟩ := exists_superpolynomial_every_rank hu hv hm hk hcop μ
  refine ⟨HD, J, hHD, fun n hn => ?_⟩
  obtain ⟨h1, h2, ⟨P, hP, -⟩, h4⟩ := h n hn
  obtain ⟨hne, c, d, hcd⟩ := h4 P hP
  have hind := algebraicIndependent_of_injective (eval₂Hom_variables_injective hu hv)
  obtain ⟨M, ha, hb⟩ := (Nat.isCoprime_iff_coprime.2 hcop).exists_SL2_col 0
  obtain ⟨g, rfl⟩ := modularImage_surjective M
  obtain ⟨F, hF, hT⟩ : ∃ F, IsJonesPolynomial n u v m k μ F ∧ IsTildeNormalization u v 2 F (J n) :=
    ⟨_, ⟨P, g, hP, hne, ⟨ha, hb⟩, hcd g ha hb⟩, two_pos, hind, by rw [h1]; exact one_ne_zero, c, d,
      by simp⟩
  exact ⟨h1, h2, ⟨F, hF, hT⟩, exists_isWeightJonesPolynomial hu hv hF hT⟩

end FurtherTheory
