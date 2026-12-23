/-
The integrals over the Deligne–Mumford spaces are the numbers of the recursions.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Naturality
import Canon.Lemmas.GromovWitten.ELSV.Uniqueness
import Canon.Lemmas.GromovWitten.Mumford.Constants

/-!
# Integrals over the Deligne–Mumford spaces

Let `lam g n j` be classes with the laws of the Chern classes `λ_j` of the Hodge bundle which
satisfy the formula of Ekedahl, Lando, Shapiro and Vainshtein for large pole orders.  Then the
linear Hodge integrals over the Deligne–Mumford spaces, and among them the integrals of the
cotangent line classes, are the numbers of the recursions of Witten, Kontsevich and Mumford.

## Main definitions

* `GromovWitten.lambdaIntegral M lam g j K`: the integral `∫ λ_j ∏ ψ_i^{K i}`.
* `GromovWitten.SatisfiesElsv M lam`: the formula for large pole orders.

## Main results

* `GromovWitten.lambdaIntegral_eq`: the linear Hodge integrals.
* `GromovWitten.integral_psiProduct_eq`: the integrals of the cotangent line classes.
* `GromovWitten.hodgeCharacter_eq_of_elsv`: Mumford's formula for the Chern characters.
* `GromovWitten.integral_aeval_eq_of_elsv`: the integrals of all polynomials in the `λ_j`.
-/

open ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset TopologicalRecursion.Local Homfly.TorusKnot
open scoped Nat

noncomputable section

namespace GromovWitten

variable (M : ModuliIntersectionData.{1}) (lam : ∀ g n, ℕ → evenRing (M.space g n))

/-- The linear Hodge integral `∫ λ_j ∏ ψ_i^{K i}` over the moduli space. -/
def lambdaIntegral (g j : ℕ) {n : ℕ} (K : Fin n → ℕ) : ℂ :=
  M.integral g n ((∏ i, evenPsi M i ^ K i) * lam g n j : evenRing (M.space g n))

/-- The classes satisfy the **formula of Ekedahl, Lando, Shapiro and Vainshtein** for all large pole
orders `w i`: the coefficient of the connected part of the series of factorisations is
`∏ w_i ^ w_i / (w_i - 1)!` times the integral of `∑ (-1)^j λ_j / ∏ (1 - w_i ψ_i)`. -/
def SatisfiesElsv : Prop :=
  ∀ g n : ℕ, 2 ≤ 2 * g + n → ∃ N, ∀ w : Fin (n + 1) → ℕ+, (∀ i, N ≤ (w i : ℕ)) →
    (cumulant factorizationSeries (w 0) (List.ofFn (Fin.tail w))).coeff
        (2 * (g : ℤ) - 1 + n + (∑ i, (w i : ℕ) : ℕ)) =
      (∏ i, ((w i : ℕ) : ℂ) ^ (w i : ℕ) / (((w i : ℕ) - 1)! : ℂ)) *
        ∑ K ∈ Fintype.piFinset fun _ : Fin (n + 1) => range (3 * g + (n + 1)),
          (∏ i, ((w i : ℕ) : ℂ) ^ K i) * ∑ j ∈ range (g + 1), (-1) ^ j * lambdaIntegral M lam g j K

variable {M lam} {g n : ℕ}

/-- In the recursion the class `λ_j` of a degree above the genus vanishes. -/
theorem hodgeNumber_X_eq_zero_of_lt {j : ℕ} (hj : g < j) (d : Multiset ℕ) :
    hodgeNumber g d (MvPolynomial.X j : MvPolynomial ℕ ℂ) = 0 := by
  have := map_hodgeNumber (algebraMap ℚ ℂ) g d (MvPolynomial.X j)
  rwa [hodgeNumber_X_eq_zero hj, map_zero, MvPolynomial.map_X, eq_comm] at this

/-- In the recursion the class `λ_0` is one. -/
theorem hodgeNumber_X_zero (g : ℕ) (d : Multiset ℕ) :
    hodgeNumber g d (MvPolynomial.X 0 : MvPolynomial ℕ ℂ) = psiNumber g d := by
  rw [← eq_ratCast (algebraMap ℚ ℂ), ← hodgeNumber_one, hodgeNumber, hodgeNumber,
    MvPolynomial.eval₂_X, chernClassPolynomial, map_one, MvPolynomial.eval₂_one]

variable (hM : M.IsDeligneMumford) (H : IsHodgeFamily M lam)
include hM H

/-- A linear Hodge integral of the wrong degree vanishes. -/
theorem lambdaIntegral_eq_zero (h : 2 < 2 * g + n) {j : ℕ} {K : Fin n → ℕ}
    (hK : ∑ i, K i + j + 3 ≠ 3 * g + n) : lambdaIntegral M lam g j K = 0 := by
  rw [lambdaIntegral, MulMemClass.coe_mul, coe_prod_evenPsi_pow]
  exact (integralFacts_of_isDeligneMumford hM).eq_zero h
    ((isPureDegree_psiProduct M K).mul (H.isPureDegree g n h j)) (by rw [← sum_mul]; omega)

/-- **The dilaton equation** of the linear Hodge integrals. -/
theorem lambdaIntegral_snoc_one (h : 2 < 2 * g + n) (j : ℕ) (K : Fin n → ℕ) :
    lambdaIntegral M lam g j (Fin.snoc K 1 : Fin (n + 1) → ℕ) =
      (2 * (g : ℂ) - 2 + n) * lambdaIntegral M lam g j K := by
  have := FurtherTheory.isPushforward_psiProduct_snoc_succ hM h K 0 (lam g n j)
  rw [kappaClass_zero_eq hM (psiGluingFacts_of_isDeligneMumford hM)
    (forgetFacts_of_isDeligneMumford hM) (gluingBaseChange_of_isDeligneMumford hM) h, smul_one_mul,
    smul_mul_assoc, map_smul, smul_eq_mul] at this
  rw [lambdaIntegral, lambdaIntegral, MulMemClass.coe_mul, MulMemClass.coe_mul,
    coe_prod_evenPsi_pow, coe_prod_evenPsi_pow, this, ← H.forget g n h j, coe_evenPullback]

/-- The linear Hodge integrals over the curves with marked points. -/
theorem lambdaIntegral_eq_of_pos (hE : SatisfiesElsv M lam) (h : 2 ≤ 2 * g + n) (j : ℕ)
    (K : Fin (n + 1) → ℕ) : lambdaIntegral M lam g j K =
      hodgeNumber g (univ.val.map K) (MvPolynomial.X j : MvPolynomial ℕ ℂ) := by
  have hs : 2 < 2 * g + (n + 1) := by omega
  have hcard : Multiset.card (labels K univ) = n + 1 := by
    rw [TopologicalRecursion.Local.card_labels, card_univ, Fintype.card_fin]
  have hsum : (labels K univ).sum = ∑ i, K i := sum_labels K univ
  -- both sides vanish off the dimension and above the genus
  have h0 : ∀ i, ∑ i, K i + i + 3 ≠ 3 * g + (n + 1) →
      hodgeNumber g (labels K univ) (MvPolynomial.X i : MvPolynomial ℕ ℂ) = 0 := fun i hi =>
    hodgeNumber_eq_zero g _ (MvPolynomial.isWeightedHomogeneous_X ℂ id i) (by
      rw [hcard, hsum]; exact hi)
  by_cases hd : ∑ i, K i + j + 3 = 3 * g + (n + 1)
  swap
  · rw [lambdaIntegral_eq_zero hM H hs hd, ← h0 j hd]
    rfl
  by_cases hj : g < j
  · rw [lambdaIntegral, H.eq_zero g _ hs j hj, mul_zero]
    exact (map_zero _).trans (hodgeNumber_X_eq_zero_of_lt hj _).symm
  obtain ⟨N, hN⟩ := hE g n h
  have key := eq_hodgeNumber_of_elsv h N
    (A := fun K => ∑ j ∈ range (g + 1), (-1) ^ j * lambdaIntegral M lam g j K) hN (K := K)
    fun i => by
      have := single_le_sum (f := K) (fun i _ => Nat.zero_le _) (mem_univ i)
      omega
  rw [hodgeNumber_dualHodgePolynomial] at key
  simp only [one_pow, mul_one] at key
  rw [sum_eq_single j, sum_eq_single j] at key
  · exact mul_left_cancel₀ (pow_ne_zero j (by norm_num : (-1 : ℂ) ≠ 0)) key
  · exact fun i _ hi => by rw [h0 i (by omega), mul_zero]
  · exact fun h => absurd (mem_range.2 (by omega)) h
  · exact fun i _ hi => by rw [lambdaIntegral_eq_zero hM H hs (by omega), mul_zero]
  · exact fun h => absurd (mem_range.2 (by omega)) h

/-- **The linear Hodge integrals** over the Deligne–Mumford spaces are the numbers of the
recursions. -/
theorem lambdaIntegral_eq (hE : SatisfiesElsv M lam) (h : 2 < 2 * g + n) (j : ℕ)
    (K : Fin n → ℕ) : lambdaIntegral M lam g j K =
      hodgeNumber g (univ.val.map K) (MvPolynomial.X j : MvPolynomial ℕ ℂ) := by
  obtain _ | n := n
  swap
  · exact lambdaIntegral_eq_of_pos hM H hE (by omega) j K
  have h1 := lambdaIntegral_snoc_one hM H h j K
  rw [lambdaIntegral_eq_of_pos hM H hE (by omega), map_snoc_eq,
    hodgeNumber_one_cons g _ (by omega)] at h1
  refine (mul_left_cancel₀ ?_ ((congrArg (· * _) ?_).trans h1)).symm
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ g by omega)
    rw [show (2 * ((2 + m : ℕ) : ℂ) - 2 + (0 : ℕ)) = ((2 * m + 2 : ℕ) : ℂ) by push_cast; ring]
    exact Nat.cast_ne_zero.2 (by omega)
  · simp

/-- **The integrals of the cotangent line classes** over the Deligne–Mumford spaces are the numbers
of Witten and Kontsevich. -/
theorem integral_psiProduct_eq (hE : SatisfiesElsv M lam) (h : 2 < 2 * g + n) (K : Fin n → ℕ) :
    M.integral g n (psiProduct M K) = psiNumber g (univ.val.map K) := by
  have := lambdaIntegral_eq hM H hE h 0 K
  rw [lambdaIntegral, H.zero g n h, mul_one, coe_prod_evenPsi_pow] at this
  rw [this, hodgeNumber_X_zero]

/-- The integral of `λ_1` over the elliptic curves. -/
theorem integral_lambda_one_one (hE : SatisfiesElsv M lam) :
    M.integral 1 1 (lam 1 1 1) = 1 / 24 := by
  have e := lambdaIntegral_eq hM H hE (g := 1) (n := 1) (by norm_num) 1 fun _ => 0
  have h1 : MvPolynomial.map (algebraMap ℚ ℂ) (chernClassPolynomial 1) = MvPolynomial.X 0 * 1 := by
    simp [chernClassPolynomial]
  have h2 : hodgeCharNumber 1 {0} {0} = 1 / 24 := by decide +kernel
  rw [hodgeNumber_eq_evalMonomials, MvPolynomial.eval₂_X, h1, evalMonomials_X_mul,
    evalMonomials_one] at e
  simpa [lambdaIntegral, h2] using e

variable (hfree : HasFreeClasses M)
include hfree

/-- **Mumford's formula** for the Chern characters of the Hodge bundle. -/
theorem hodgeCharacter_eq_of_elsv (hE : SatisfiesElsv M lam) (p : ℕ) (hn : 1 ≤ n)
    (h : 2 < 2 * g + n) : (hodgeCharacter lam p g n : ComplexCohomology (M.space g n)) =
      bernoulliFactor p • mumfordClass M (2 * p + 1) g n :=
  H.hodgeCharacter_eq hM hfree (fun _ _ _ h K => integral_psiProduct_eq hM H hE h K)
    (integral_lambda_one_one hM H hE) p g n hn h

/-- **The integrals of polynomials in the Chern classes** of the Hodge bundle over the
Deligne–Mumford spaces are the numbers of the recursions. -/
theorem integral_aeval_eq_of_elsv (hE : SatisfiesElsv M lam) (h : 2 < 2 * g + n)
    (P : MvPolynomial ℕ ℂ) (K : Fin n → ℕ) :
    M.integral g n ((∏ i, evenPsi M i ^ K i) * MvPolynomial.aeval (lam g n) P :
        evenRing (M.space g n)) = hodgeNumber g (univ.val.map K) P := by
  have e : lam g n = chernClassOf fun i => hodgeCharacter lam i g n :=
    funext (H.eq_aeval_hodgeCharacter hM hfree h)
  rw [e]
  exact integral_aeval_chernClassOf_eq K (fun c => insertedIntegral_eq hM H.isHodgeCharacter
    (fun _ _ _ h K => integral_psiProduct_eq hM H hE h K) h c
    (fun j _ _ _ hn h => hodgeCharacter_eq_of_elsv hM H hfree hE j hn h) K) P

end GromovWitten
