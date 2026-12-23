/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PositiveRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PrincipalLift
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ProdZPow

/-!
# Regular monomials on a cluster Poisson variety

A monomial in the coordinates of a seed of a cluster Poisson variety that is a Laurent polynomial
in the coordinates of the neighbouring seed at `j` pairs non-negatively with the column of `j`.

## Main statements

* `FurtherTheorems.ThetaBases.inv_one_add_notMem_adjoin`;
* `FurtherTheorems.ThetaBases.nonneg_of_mem_frozenXUpperAlgebra`.
-/

namespace FurtherTheorems.ThetaBases

open Cluster GarsideBaxter GarsideBaxter.DonaldsonThomas MvPolynomial Matrix

section Adjoin

variable {F K κ : Type*} [Field F] [Field K] [Algebra F K] [Fintype κ] {y : κ → K}

/-- **The inverse of `1 + y j` is no Laurent polynomial** in algebraically independent elements. -/
theorem inv_one_add_notMem_adjoin (hy : AlgebraicIndependent F y) (j : κ) :
    (1 + y j)⁻¹ ∉ Algebra.adjoin F (Set.range y ∪ Set.range fun s => (y s)⁻¹) := by
  classical
  intro h
  obtain ⟨N, R, hR⟩ := exists_mul_prod_pow_eq_aeval hy.ne_zero h
  have h1 : R * (1 + X j) = ∏ s, X s ^ N s := hy (by
    simp only [map_mul, map_add, map_one, aeval_X, map_prod, map_pow, ← hR]
    field_simp [hy.one_add_ne_zero j])
  have h2 := congrArg (eval (Function.update (fun _ => 1) j (-1 : F))) h1
  simp only [map_mul, map_add, map_one, eval_X, Function.update_self, add_neg_cancel, mul_zero,
    map_prod, map_pow] at h2
  refine Finset.prod_ne_zero_iff.2 (fun s _ => pow_ne_zero _ ?_) h2.symm
  by_cases hs : s = j
  · subst hs
    simp
  · simp [hs]

end Adjoin

variable {J k : Type*} [Fintype J] [DecidableEq J] [Field k] {ex : Finset J}

/-- **The exponents of a regular monomial** pair non-negatively with the columns of the
exchangeable indices. -/
theorem nonneg_of_mem_frozenXUpperAlgebra {ε : Matrix J J ℤ} (ks : List ex) {m : J → ℤ}
    (hf : ∏ i, xMutationRun ε (ks.map Subtype.val)
      (fun j => algebraMap (MvPolynomial J k) (FractionRing (MvPolynomial J k)) (X j)) i ^ m i ∈
        frozenXUpperAlgebra ε ex k) (j : ex)
    (hj : (ks.map Subtype.val).foldl (matrixMutation id) ε j.1 j.1 = 0) :
    0 ≤ ∑ i, (ks.map Subtype.val).foldl (matrixMutation id) ε i j.1 * m i := by
  set η := (ks.map Subtype.val).foldl (matrixMutation id) ε
  set x : J → FractionRing (MvPolynomial J k) := fun j => algebraMap (MvPolynomial J k) _ (X j)
  set y := xMutationRun ε (ks.map Subtype.val) x
  have hy : AlgebraicIndependent k y := (coordinates_xMutationRun (ks.map Subtype.val) ε
    (isTranscendenceBasis_algebraMap_X J k).1 (adjoin_range_algebraMap_X J k)).1
  set y' := xMutationValue η j.1 y
  have hrun : xMutationRun ε ((ks ++ [j]).map Subtype.val) x = y' := by
    rw [List.map_append, xMutationRun_append]
    rfl
  have hy' : AlgebraicIndependent k y' := hrun ▸ (coordinates_xMutationRun _ ε
    (isTranscendenceBasis_algebraMap_X J k).1 (adjoin_range_algebraMap_X J k)).1
  have hmem := Algebra.mem_iInf.1 hf (ks ++ [j])
  rw [hrun] at hmem
  set W := Algebra.adjoin k (Set.range y' ∪ Set.range fun s => (y' s)⁻¹)
  set u := y' j.1 with hu
  have hu1 : 1 + u ≠ 0 := hy'.one_add_ne_zero j.1
  have huy : y j.1 = u⁻¹ := by simp [hu, y', xMutationValue]
  -- the coordinates up to powers of `1 + u` are monomials
  have hmono : ∀ i, ∃ a : J → ℤ, y i = (∏ s, y' s ^ a s) * (1 + u) ^ η i j.1 := by
    intro i
    by_cases hi : i = j.1
    · refine ⟨Pi.single j.1 (-1), ?_⟩
      rw [hi, hj, zpow_zero, mul_one, prod_zpow_single, zpow_neg_one, huy]
    · refine ⟨Pi.single i 1 + Pi.single j.1 (max (-η i j.1) 0), ?_⟩
      have hval : y' i = y i * (1 + u ^ Int.sign (η i j.1)) ^ (-η i j.1) := by
        simp only [y', xMutationValue, if_neg hi]
        rw [huy, inv_zpow', neg_neg]
      have hyi : y i = y' i * (1 + u ^ Int.sign (η i j.1)) ^ η i j.1 := by
        by_cases hη : η i j.1 = 0
        · simp [hval, hη]
        · have hc : 1 + u ^ Int.sign (η i j.1) ≠ 0 := fun h0 => hy'.ne_zero i (by
            rw [hval, h0, zero_zpow _ (neg_ne_zero.2 hη), mul_zero])
          rw [hval, mul_assoc, ← zpow_add₀ hc, neg_add_cancel, zpow_zero, mul_one]
      have hsign := one_add_zpow_neg_sign (hy'.ne_zero j.1) (-η i j.1)
      rw [Int.sign_neg, neg_neg, neg_neg, ← hu] at hsign
      have hsplit : ∏ s, y' s ^ (Pi.single i 1 + Pi.single j.1 (max (-η i j.1) 0) : J → ℤ) s =
          y' i * u ^ max (-η i j.1) 0 := by
        rw [prod_zpow_add hy'.ne_zero, prod_zpow_single, prod_zpow_single, zpow_one]
      rw [hsplit, hyi, hsign, mul_assoc]
  choose a ha using hmono
  set e := ∑ i, η i j.1 * m i
  set b : J → ℤ := fun s => ∑ i, a i s * m i
  have hfe : ∏ i, y i ^ m i = (∏ s, y' s ^ b s) * (1 + u) ^ e := by
    simp only [ha, mul_zpow, Finset.prod_mul_distrib, ← Finset.prod_zpow, ← _root_.zpow_mul]
    rw [Finset.prod_comm, prod_zpow_eq hu1]
    congr 1
    exact Finset.prod_congr rfl fun s _ => prod_zpow_eq (hy'.ne_zero s) _ _
  by_contra! he
  refine inv_one_add_notMem_adjoin hy' j.1 ?_
  have h1 : (1 + u)⁻¹ = (∏ i, y i ^ m i) * (∏ s, y' s ^ (-b s)) * (1 + u) ^ (-e - 1).toNat := by
    rw [hfe, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    simp only [zpow_neg, Finset.prod_inv_distrib]
    have hb : ∏ s, y' s ^ b s ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun s _ => zpow_ne_zero _ (hy'.ne_zero s)
    rw [mul_right_comm (∏ s, y' s ^ b s), mul_inv_cancel₀ hb, one_mul, ← zpow_add₀ hu1,
      show e + (-e - 1) = -1 by ring, zpow_neg_one]
  rw [h1]
  exact W.mul_mem (W.mul_mem hmem (prod_zpow_mem_adjoin hy'.ne_zero _))
    (W.pow_mem (W.add_mem W.one_mem (Algebra.subset_adjoin (Or.inl ⟨j.1, rfl⟩))) _)

end FurtherTheorems.ThetaBases
