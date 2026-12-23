/-
Hodge integrals of products of Chern classes and of products of Chern characters.
-/
import Canon.Lemmas.GromovWitten.Main

/-!
# Products of Chern classes and of Chern characters

The integrals over the Deligne–Mumford spaces of a product of Chern classes of the Hodge bundle, and
of a product of its Chern characters, as the numbers `hodgeNumber` and `hodgeCharNumber`.

## Main results

* `GromovWitten.integral_mul_psiProduct_eq_of_elsv`: a single class `λ_j`.
* `GromovWitten.integral_prod_eq_of_elsv`: products of the classes `λ_j`.
* `GromovWitten.integral_prod_powerSum_eq_of_elsv`: products of the Chern characters.
-/

open ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon Finset

noncomputable section

namespace GromovWitten

variable {M : ModuliIntersectionData.{1}} {lam : ∀ g n, ℕ → evenRing (M.space g n)} {g n : ℕ}

/-- A product of the classes `λ_j` and of powers of the cotangent line classes. -/
theorem coe_prod_evenPsi_mul_aeval_prod (l : List ℕ) (K : Fin n → ℕ) :
    (((∏ i, evenPsi M i ^ K i) * MvPolynomial.aeval (lam g n) (l.map MvPolynomial.X :
        List (MvPolynomial ℕ ℂ)).prod : evenRing (M.space g n)) : ComplexCohomology (M.space g n)) =
      (l.map fun j => (lam g n j : ComplexCohomology (M.space g n))).prod * psiProduct M K := by
  rw [mul_comm, Subalgebra.coe_mul, coe_prod_evenPsi_pow, map_list_prod, List.map_map,
    ← Subalgebra.coe_val, map_list_prod, List.map_map]
  congr 2
  exact List.map_congr_left fun j _ => by simp

variable (hM : M.IsDeligneMumford) (H : IsHodgeFamily M lam) (hE : SatisfiesElsv M lam)

include hM H hE

/-- **The integrals of a single class** `λ_j`. -/
theorem integral_mul_psiProduct_eq_of_elsv (h : 2 < 2 * g + n) (j : ℕ) (K : Fin n → ℕ) :
    M.integral g n ((lam g n j : ComplexCohomology (M.space g n)) * psiProduct M K) =
      hodgeNumber g (univ.val.map K) (MvPolynomial.X j : MvPolynomial ℕ ℂ) := by
  rw [← lambdaIntegral_eq hM H hE h, lambdaIntegral, mul_comm, Subalgebra.coe_mul,
    coe_prod_evenPsi_pow]

variable (hfree : HasFreeClasses M)

include hfree

/-- **The integrals of products of the classes** `λ_j`. -/
theorem integral_prod_eq_of_elsv (h : 2 < 2 * g + n) (l : List ℕ) (K : Fin n → ℕ) :
    M.integral g n ((l.map fun j => (lam g n j : ComplexCohomology (M.space g n))).prod *
        psiProduct M K) = hodgeNumber g (univ.val.map K) (l.map MvPolynomial.X).prod := by
  rw [← integral_aeval_eq_of_elsv hM H hfree hE h, coe_prod_evenPsi_mul_aeval_prod]

/-- **The integrals of products of the Chern characters**, which are the power sums `s m` of the
Chern roots divided by `m!`. -/
theorem integral_prod_powerSum_eq_of_elsv (h : 2 < 2 * g + n)
    {s : ℕ → ComplexCohomology (M.space g n)}
    (hs : ∀ m, ((m + 1 : ℕ) : ℂ) • (lam g n (m + 1) : ComplexCohomology (M.space g n)) =
      ∑ p ∈ antidiagonal m, (-1 : ℂ) ^ p.1 • (s (p.1 + 1) * lam g n p.2))
    (l : List ℕ) (K : Fin n → ℕ) :
    M.integral g n ((l.map fun j => ((2 * j + 1).factorial : ℂ)⁻¹ • s (2 * j + 1)).prod *
        psiProduct M K) = hodgeCharNumber g l (univ.val.map K) := by
  have h1 : (fun m => (-1 : ℂ) ^ m • s (m + 1)) =
      logSeq fun j => (lam g n j : ComplexCohomology (M.space g n)) :=
    eq_logSeq_of_isExpSeq ⟨by rw [H.zero g n h]; rfl, fun m => (hs m).trans
      (sum_congr rfl fun p _ => (smul_mul_assoc _ _ _).symm)⟩
  have h2 : ∀ j, ((2 * j + 1).factorial : ℂ)⁻¹ • s (2 * j + 1) =
      (hodgeCharacter lam j g n : ComplexCohomology (M.space g n)) := fun j => by
    have h3 := congrFun h1 (2 * j)
    rw [pow_mul, neg_one_sq, one_pow, one_smul] at h3
    exact congrArg _ (h3.trans (map_logSeq (evenRing (M.space g n)).val (H.zero g n h)
      (f := fun j => (lam g n j : ComplexCohomology (M.space g n))) (fun _ => rfl) (2 * j)).symm)
  rw [← insertedIntegral_eq hM H.isHodgeCharacter
    (fun _ _ _ h K => integral_psiProduct_eq hM H hE h K) h l
    (fun j _ _ _ hn h => hodgeCharacter_eq_of_elsv hM H hfree hE j hn h), insertedIntegral,
    insertedClass, mul_comm, Subalgebra.coe_mul, coe_prod_evenPsi_pow, ← Subalgebra.coe_val,
    Multiset.map_coe, Multiset.prod_coe, map_list_prod, List.map_map]
  congr 3
  exact List.map_congr_left fun j _ => h2 j

end GromovWitten
