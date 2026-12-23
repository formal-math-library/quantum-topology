/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ProdZPow
import Canon.Lemmas.FurtherTheorems.ThetaBases.Proofs.ChamberRun
import Canon.Lemmas.FurtherTheorems.ThetaBases.RegularMonomial

/-!
# Monomials of the seeds of `A` and `X` as monomials of the seeds of `A_prin`

The initial seed of `A_prin` has the exchange matrix with the blocks `ε`, `1`, `-1` and `0`, and is
mutated at the indices of the first copy.  With the coefficients `1` its cluster monomials are those
of `A`.  With the variables `1` a monomial in the Poisson coordinates of a seed of `X` is a monomial
in the variables of a seed of `A_prin`, which is a cluster monomial when the function is regular.

## Main statements

* `FurtherTheorems.ThetaBases.prod_principalARun_fromBlocks`;
* `FurtherTheorems.ThetaBases.nonneg_tropicalXRun_of_mem`;
* `FurtherTheorems.ThetaBases.prod_principalARun_eq_prod_xMutationRun`.
-/

namespace FurtherTheorems.ThetaBases

open Cluster Matrix FockGoncharov GarsideBaxter GarsideBaxter.DonaldsonThomas MvPolynomial

variable {ι : Type*} {ex : Finset ι}

/-- An exchangeable index in the first copy. -/
def firstIndex (j : ex) : (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) :=
  ⟨.inl j, Finset.mem_map_of_mem _ j.2⟩

/-- A list of mutations in the first copy. -/
theorem map_firstIndex (ks : List ex) :
    (ks.map firstIndex).map Subtype.val = (ks.map Subtype.val).map (Sum.inl : ι → ι ⊕ ι) := by
  simp [Function.comp_def, firstIndex]

variable [DecidableEq ι] {ε : Matrix ι ι ℤ}

/-- The first half of a tropical point of the dual of `A_prin` is one of the dual of `A`. -/
theorem tropicalXRun_fromBlocks_inl (ε : Matrix ι ι ℤ) (ks : List ex) (q : ι ⊕ ι → ℤ) (i : ι) :
    tropicalXRun (fromBlocks ε 1 (-1) 0).transpose ((ks.map firstIndex).map Subtype.val) q
        (.inl i) =
      tropicalXRun ε.transpose (ks.map Subtype.val) (q ∘ Sum.inl) i := by
  rw [map_firstIndex, tropicalXRun_comp Sum.inl_injective]
  rfl

/-- The exchange matrix of a seed of `A_prin` in the first copy is that of the seed of `A`. -/
theorem foldl_fromBlocks_inl (ε : Matrix ι ι ℤ) (ks : List ex) (i j : ι) :
    ((ks.map firstIndex).map Subtype.val).foldl (matrixMutation id) (fromBlocks ε 1 (-1) 0)
        (.inl i) (.inl j) = (ks.map Subtype.val).foldl (matrixMutation id) ε i j := by
  rw [map_firstIndex]
  exact congrFun (congrFun (submatrix_foldl_matrixMutation Sum.inl_injective _ _) i) j

variable [Fintype ι] {F : Type*} [Field F] {x : ι → F}

/-- **The monomials of `A`** are those of `A_prin` with the coefficients `1`. -/
theorem prod_principalARun_fromBlocks (ε : Matrix ι ι ℤ) (ks : List ex) (x : ι → F)
    (a : ι ⊕ ι → ℤ) :
    ∏ t, principalARun (fromBlocks ε 1 (-1) 0) ((ks.map firstIndex).map Subtype.val)
        (Sum.elim (Sum.elim x 1) 1) (.inl t) ^ a t =
      ∏ i, principalARun ε (ks.map Subtype.val) (Sum.elim x 1) (.inl i) ^ a (.inl i) := by
  have h := congrFun (principalARun_sumElim_one (ks.map Subtype.val)
    (fromBlocks ε 1 (-1) 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) x)
  have hε : (fromBlocks ε 1 (-1) 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ).submatrix Sum.inl Sum.inl = ε := by
    ext a b
    simp
  simp only [map_firstIndex, h, hε, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.one_apply, _root_.one_zpow, Finset.prod_const_one, mul_one]

variable {d : ι → ℕ+}

/-- The coordinates of a point of weight `0` in a seed of `A_prin`. -/
theorem tropicalXRun_vecMul
    (hrank : IsScaledFullRank (Sum.elim d d)
      ((fromBlocks ε 1 (-1) 0).transpose.submatrix id Subtype.val :
        Matrix (ι ⊕ ι) (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) ℤ))
    (ks : List ex) (n : ι → ℤ) (t : ι ⊕ ι) :
    tropicalXRun (fromBlocks ε 1 (-1) 0).transpose ((ks.map firstIndex).map Subtype.val)
        (Sum.elim (vecMul n ε) n) t =
      ∑ i, ((ks.map firstIndex).map Subtype.val).foldl (matrixMutation id)
        (fromBlocks ε 1 (-1) 0) (.inl i) t * tropicalARun ε.transpose (ks.map Subtype.val) n i := by
  have h1 : Sum.elim (vecMul n ε) n =
      (fromBlocks ε 1 (-1) 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ).transpose *ᵥ Sum.elim n 0 := by
    funext t
    rcases t with j | j
    · simp [mulVec, vecMul, dotProduct, Fintype.sum_sum_type, mul_comm]
    · simp [mulVec, dotProduct, Fintype.sum_sum_type, one_apply]
  have hε : (fromBlocks ε 1 (-1) 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ).transpose.submatrix Sum.inl
      Sum.inl = ε.transpose := by
    ext a b
    simp
  rw [h1, tropicalXRun_mulVec (ks.map firstIndex) hrank]
  simp only [map_firstIndex, tropicalARun_sumElim_zero, hε]
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- **A regular monomial of `X` is a cluster monomial of `A_prin`.** -/
theorem nonneg_tropicalXRun_of_mem {k : Type*} [Field k]
    (hrank : IsScaledFullRank (Sum.elim d d)
      ((fromBlocks ε 1 (-1) 0).transpose.submatrix id Subtype.val :
        Matrix (ι ⊕ ι) (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) ℤ))
    (ks : List ex) (n : ι → ℤ)
    (hf : ∏ i, xMutationRun ε (ks.map Subtype.val)
      (fun j => algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (X j)) i ^
        tropicalARun ε.transpose (ks.map Subtype.val) n i ∈ frozenXUpperAlgebra ε ex k) {j : ι}
    (hj : j ∈ ex) :
    0 ≤ tropicalXRun (fromBlocks ε 1 (-1) 0).transpose ((ks.map firstIndex).map Subtype.val)
      (Sum.elim (vecMul n ε) n) (.inl j) := by
  rw [tropicalXRun_vecMul hrank]
  simp only [foldl_fromBlocks_inl]
  refine nonneg_of_mem_frozenXUpperAlgebra ks hf ⟨j, hj⟩ ?_
  rw [← foldl_fromBlocks_inl]
  exact (isScaledFullRank_foldl (ks.map firstIndex) hrank).apply_self (firstIndex ⟨j, hj⟩)

/-- **The monomials of `X`** are those of `A_prin` with the variables `1`. -/
theorem prod_principalARun_eq_prod_xMutationRun {P : Set F} (hP : IsPositivePart P)
    (hx : ∀ i, x i ∈ P)
    (hrank : IsScaledFullRank (Sum.elim d d)
      ((fromBlocks ε 1 (-1) 0).transpose.submatrix id Subtype.val :
        Matrix (ι ⊕ ι) (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) ℤ))
    (ks : List ex) (n : ι → ℤ) :
    ∏ t, principalARun (fromBlocks ε 1 (-1) 0) ((ks.map firstIndex).map Subtype.val)
        (Sum.elim (Sum.elim 1 x) 1) (.inl t) ^
          tropicalXRun (fromBlocks ε 1 (-1) 0).transpose ((ks.map firstIndex).map Subtype.val)
            (Sum.elim (vecMul n ε) n) t =
      ∏ i, xMutationRun ε (ks.map Subtype.val) x i ^
        tropicalARun ε.transpose (ks.map Subtype.val) n i := by
  set z : (ι ⊕ ι) ⊕ (ι ⊕ ι) → F := Sum.elim (Sum.elim 1 x) 1
  have hz : ∀ t, z t ∈ P := by
    rintro ((i | i) | i)
    exacts [hP.one_mem, hx i, hP.one_mem]
  have hne := fun t => hP.ne_zero
    (principalARun_mem hP ((ks.map firstIndex).map Subtype.val) (fromBlocks ε 1 (-1) 0) hz t)
  have hε : (fromBlocks ε 1 (-1) 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ).submatrix Sum.inl Sum.inl = ε := by
    ext a b
    simp
  have hxi : ∀ i, xMutationRun ε (ks.map Subtype.val) x i =
      ∏ t, principalARun (fromBlocks ε 1 (-1) 0) ((ks.map firstIndex).map Subtype.val) z (.inl t) ^
        ((ks.map firstIndex).map Subtype.val).foldl (matrixMutation id) (fromBlocks ε 1 (-1) 0)
          (.inl i) t := by
    intro i
    have h1 := congrFun (xMutationRun_xLift_of_mem hP (ks.map firstIndex) hrank hz) (.inl i)
    rw [xLift, principalARun_inr_eq_one _ _ (fun _ => rfl), one_mul] at h1
    rw [← h1, map_firstIndex, xMutationRun_comp Sum.inl_injective, hε]
    congr 1
    funext j
    simp [xLift, z, Fintype.prod_sum_type, one_apply]
  simp only [tropicalXRun_vecMul hrank, hxi, ← Finset.prod_zpow, ← _root_.zpow_mul]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun t _ => (prod_zpow_eq (hne _) _ _).symm

end FurtherTheorems.ThetaBases
