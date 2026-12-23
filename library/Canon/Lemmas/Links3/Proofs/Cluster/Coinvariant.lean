import Canon.Lemmas.Cluster.ResidueRank.Move.Coinvariant
import Canon.Lemmas.Links3.Algebra.CoinvariantIdeal

/-!
# The coinvariant algebra of a product of symmetric groups

The proof that compares residues under cluster moves uses the quotient of a polynomial ring by the
elementary symmetric polynomials of blocks of variables, with a functional given by the coefficient
of a monomial in the product with the Vandermonde determinants.  They are the official coinvariant
algebra of a product of symmetric groups and the integral on it.

## Main results

* `Published3.Links.Coinvariant.relationIdeal_eq`: the ideals.
* `Published3.Links.Coinvariant.coinvariantEquiv`: the algebras.
* `Published3.Links.Coinvariant.coinvariantForm_eq`: the functionals on polynomials.
* `Published3.Links.Coinvariant.coinvariantLift_eq`: the functionals on the algebras.
-/

noncomputable section

open Cluster.ResidueRank Equiv MvPolynomial

namespace Published3.Links.Coinvariant

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Type*) [Field K] (n : ι → ℕ)

omit [Fintype ι] [DecidableEq ι] in
/-- The coefficients of the polynomial with the variables of a block as roots. -/
theorem coeff_blockPoly_eq {k : ι} {i : ℕ} (h : i ≤ n k) : (blockPoly K n k).coeff i =
    (-1) ^ (n k - i) * rename (Sigma.mk k) (esymm (Fin (n k)) K (n k - i)) := by
  rw [coeff_blockPoly h, esymm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.prod_neg, (Finset.mem_powersetCard.1 ht).2, map_prod]
  simp

omit [DecidableEq ι] in
/-- The ideal of the relations is that of the coinvariant algebra of a product of symmetric
groups. -/
theorem relationIdeal_eq : relationIdeal K n =
    coinvariantIdeal K (Perm.sigmaCongrRightHom fun k => Fin (n k)).range := by
  classical
  rw [coinvariantIdeal_sigma]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨⟨k, i⟩, rfl⟩
    dsimp only
    rw [coeff_blockPoly_eq K n i.isLt.le]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, _, Nat.sub_pos_of_lt i.isLt, rfl⟩)
  · rintro _ ⟨k, j, hj, rfl⟩
    by_cases hjn : j ≤ n k
    · have h := coeff_blockPoly_eq K n (Nat.sub_le (n k) j)
      rw [Nat.sub_sub_self hjn] at h
      have h1 : rename (Sigma.mk k) (esymm (Fin (n k)) K j) =
          (-1) ^ j * (blockPoly K n k).coeff (n k - j) := by
        rw [h, ← mul_assoc, ← mul_pow]
        simp
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨k, ⟨n k - j, by omega⟩⟩, rfl⟩)
    · rw [esymm, Finset.powersetCard_eq_empty.2 (by simpa using hjn), Finset.sum_empty, map_zero]
      exact Ideal.zero_mem _

/-- The two coinvariant algebras are the same quotient of the polynomial ring. -/
def coinvariantEquiv : Cluster.ResidueRank.Coinvariant K n ≃ₐ[K]
    CoinvariantAlgebra K (Perm.sigmaCongrRightHom fun k => Fin (n k)).range :=
  Ideal.quotientEquivAlgOfEq K (relationIdeal_eq K n)

omit [DecidableEq ι] in
/-- The isomorphism takes the class of a polynomial to its class. -/
theorem coinvariantEquiv_mk (p : MvPolynomial (Var n) K) :
    coinvariantEquiv K n (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p :=
  rfl

/-- The coefficient functional is the integral over a product of flag varieties. -/
theorem coinvariantForm_eq : coinvariantForm K n = flagIntegral K n := by
  refine LinearMap.ext fun p => ?_
  have hpos : ∀ v : Var n, 0 < (n v.1 : ℤ) := fun v => by
    have := v.2.isLt
    omega
  change coeffResidue (fun k => (n k : ℤ)) n (blockVandermonde K n) p =
    (blockAlternatingSum K n p).coeff (staircase n)
  rw [coeffResidue_apply hpos, ← alternation_staircase, alternation_apply, Finset.sum_mul,
    coeff_sum, coeff_blockAlternatingSum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun e => ?_
  have hsign : blockSign K e = ((∏ k, Perm.sign ((Equiv.inv _ e) k) : ℤˣ) : ℤ) := by
    simp [blockSign]
  have hexp (v : Var n) : Finsupp.mapDomain (sigmaCongrRight e)
      (Finsupp.equivFunOnFinite.symm fun v : Var n => (v.2 : ℕ)) v = ((e v.1).symm v.2 : ℕ) := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]
    rfl
  rw [rename_monomial, smul_mul_assoc, coeff_smul, coeff_monomial_mul', if_pos, one_mul, hsign,
    Units.smul_def, zsmul_eq_mul, smul_eq_mul]
  · congr 2
    ext v
    rw [Finsupp.tsub_apply, hexp]
    change ((n v.1 : ℤ) - 1).toNat - ((e v.1).symm v.2 : ℕ) = (((e v.1).symm v.2).rev : ℕ)
    rw [Fin.val_rev]
    omega
  · intro v
    rw [hexp]
    change ((e v.1).symm v.2 : ℕ) ≤ ((n v.1 : ℤ) - 1).toNat
    omega

/-- The functionals on the coinvariant algebras agree. -/
theorem coinvariantLift_eq [CharZero K] (x : Cluster.ResidueRank.Coinvariant K n) :
    coinvariantLift K n x = coinvariantIntegral K n (coinvariantEquiv K n x) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact LinearMap.congr_fun (coinvariantForm_eq K n) p

end Published3.Links.Coinvariant
