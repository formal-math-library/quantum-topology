/-
Hodge integrals of polynomials in the Chern classes in genus zero and one.
-/
import Canon.Lemmas.GromovWitten.Numbers.Products
import Canon.Lemmas.GromovWitten.Numbers.PsiNumbers

/-!
# Products of Chern classes in genus zero and one

In genus zero and one the square of `λ_1` vanishes, so the Chern classes of the Hodge bundle are
polynomials in `λ_1`, which is its only Chern character.  The integrals of characters of this kind
are known (`GromovWitten.insertedIntegral_eq_of_genus_le_one`), and with them those of all
polynomials in the Chern classes; freeness in large genus is not needed.

## Main results

* `GromovWitten.integral_aeval_eq_of_genus_le_one`: the integrals of polynomials.
* `GromovWitten.integral_prod_eq_of_genus_le_one`: products of the classes `λ_j`.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset FurtherTheory MvPolynomial

noncomputable section

namespace GromovWitten

/-- The Chern classes of a bundle with no Chern characters above the first. -/
theorem chernClassOf_eq_pow {A : Type*} [CommRing A] [Algebra ℂ A] {y : ℕ → A}
    (hy : ∀ i, i ≠ 0 → y i = 0) (j : ℕ) : chernClassOf y j = (j.factorial : ℂ)⁻¹ • y 0 ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain _ | j := j
    · simp [chernClassOf, chernClassPolynomial]
    · have h := ih j j.lt_succ_self
      rw [chernClassOf] at h
      rw [chernClassOf, chernClassPolynomial, Fin.sum_univ_succ, map_mul, map_mul, map_add, map_add,
        map_sum, map_sum, sum_eq_zero fun i _ => ?_, add_zero]
      · simp only [Fin.val_zero, mul_zero, Nat.sub_zero, map_mul, h, MvPolynomial.map_C, aeval_C,
          MvPolynomial.map_X, aeval_X, zero_add, Nat.factorial_one, Nat.cast_one, map_one, one_mul]
        rw [Algebra.algebraMap_eq_smul_one, smul_one_mul, mul_smul_comm, smul_smul, ← pow_succ',
          Nat.factorial_succ]
        congr 1
        push_cast
        rw [one_div, mul_inv]
      · rw [map_mul, map_mul, map_mul, map_mul, MvPolynomial.map_X, aeval_X, hy _ (by simp), mul_zero,
          zero_mul]

variable {M : ModuliIntersectionData.{1}} {lam : ∀ g n, ℕ → evenRing (M.space g n)}
  (hM : M.IsDeligneMumford) (H : IsHodgeFamily M lam) {g n : ℕ}
include hM H

/-- In genus one the square of `λ_1` is zero. -/
theorem IsHodgeFamily.sq_eq_zero (hn : 0 < n) : lam 1 n 1 ^ 2 = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact Subtype.ext (eq_zero_of_isPureDegree_gt hM (by norm_num)
      ((H.isPureDegree 1 1 (by norm_num) 1).pow 2) (by norm_num))
  | succ n hn ih => rw [← H.forget 1 n (by omega), ← map_pow, ih, map_zero]

/-- In genus zero and one the classes `λ_j` are those of a bundle whose only Chern character is
`λ_1`. -/
theorem IsHodgeFamily.eq_chernClassOf_of_genus_le_one (hg : g ≤ 1) (h : 2 < 2 * g + n) :
    lam g n = chernClassOf fun i => if i = 0 then lam g n 1 else 0 := by
  funext j
  rw [chernClassOf_eq_pow fun i hi => if_neg hi, if_pos rfl]
  obtain _ | _ | j := j
  · rw [H.zero g n h, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  · rw [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  · rw [H.eq_zero g n h _ (by omega)]
    have : lam g n 1 ^ (j + 1 + 1) = 0 := by
      obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
      · rw [H.eq_zero 0 n h _ one_pos, zero_pow (by omega)]
      · exact pow_eq_zero_of_le (by omega) (H.sq_eq_zero hM (by omega))
    rw [this, smul_zero]

variable (hE : SatisfiesElsv M lam) (hg : g ≤ 1) (h : 2 < 2 * g + n)
include hE hg h

/-- **The integrals of polynomials in the Chern classes** of the Hodge bundle over the
Deligne–Mumford spaces of genus zero and one are the numbers of the recursions. -/
theorem integral_aeval_eq_of_genus_le_one (P : MvPolynomial ℕ ℂ) (k : Fin n → ℕ) :
    M.integral g n ((∏ i, evenPsi M i ^ k i) * aeval (lam g n) P : evenRing (M.space g n)) =
      hodgeNumber g (univ.val.map k) P := by
  let y : ℕ → ∀ g n, evenRing (M.space g n) := fun j => if j = 0 then fun g n => lam g n 1 else 0
  have hy0 : y 0 = hodgeCharacter lam 0 := by
    funext g n
    exact IsHodgeFamily.hodgeCharacter_zero.symm
  have hy : (fun i => y i g n) = fun i => if i = 0 then lam g n 1 else 0 := by
    funext i
    by_cases hi : i = 0 <;> simp [y, hi]
  rw [H.eq_chernClassOf_of_genus_le_one hM hg h, ← hy]
  refine integral_aeval_chernClassOf_eq k (fun c => ?_) P
  refine insertedIntegral_eq_of_genus_le_one hM hg (fun j => ?_) (fun m hm σ j => ?_)
    (fun m hm j => ?_) (fun _ _ => ?_) (fun _ _ => integral_lambda_one_one hM H hE) h k
  · obtain rfl | hj := eq_or_ne j 0
    · exact hy0 ▸ H.isHodgeCharacter 0
    · simp only [y, if_neg hj]
      exact isHodgeCharacter_zero
  · obtain rfl | hj := eq_or_ne j 0
    · exact H.relabel g m hm σ 1
    · simp only [y, if_neg hj]
      exact map_zero _
  · obtain rfl | hj := eq_or_ne j 0
    · exact H.isPureDegree g m hm 1
    · simp only [y, if_neg hj]
      exact isPureDegree_zero
  · have := integral_psiProduct_eq hM H hE (g := 1) (n := 1) (by norm_num) fun _ => 1
    simpa [psiProduct, psiNumber_one_one] using this

/-- **The integrals of products of the classes** `λ_j` in genus zero and one. -/
theorem integral_prod_eq_of_genus_le_one (l : List ℕ) (k : Fin n → ℕ) :
    M.integral g n ((l.map fun j => (lam g n j : ComplexCohomology (M.space g n))).prod *
        psiProduct M k) = hodgeNumber g (univ.val.map k) (l.map X).prod := by
  rw [← integral_aeval_eq_of_genus_le_one hM H hE hg h, coe_prod_evenPsi_mul_aeval_prod]

end GromovWitten
