/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.ThetaBases.Chambers
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PrincipalLift
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TropicalRun
import Canon.Lemmas.FurtherTheorems.ThetaBases.BlockRun
import Canon.Lemmas.FurtherTheorems.ThetaBases.PositiveRun

/-!
# The vectors of a seed reached by a list of mutations

The seed that the mutations of a list lead to has vectors, and a tropical point whose coordinates
in that seed are non-negative at the exchangeable indices is the combination of the vectors with
these coefficients.  The monomials of the rows of the exchange matrices are the Poisson coordinates
of the seeds, for the variables and for the tropical points.

## Main statements

* `FurtherTheorems.ThetaBases.exists_isChamberVectors_principalARun`;
* `FurtherTheorems.ThetaBases.xMutationRun_xLift_of_mem`;
* `FurtherTheorems.ThetaBases.tropicalXRun_mulVec`.
-/

namespace FurtherTheorems.ThetaBases

open Cluster Matrix Finset FockGoncharov GarsideBaxter.DonaldsonThomas

variable {ι : Type*} [DecidableEq ι] {ex : Finset ι}

/-- The columns of the transposed matrix at the exchangeable indices follow the mutations. -/
theorem matrixMutation_transpose_submatrix (E : Matrix ι ι ℤ) (k : ex) :
    matrixMutation (fun j : ex => (j : ι)) (E.transpose.submatrix id Subtype.val) k =
      (matrixMutation id E k.1).transpose.submatrix id Subtype.val := by
  ext i j
  have h : (i = k.1 ∨ j = k) ↔ (j.1 = k.1 ∨ i = k.1) := by rw [or_comm, Subtype.ext_iff]
  simp only [matrixMutation, of_apply, submatrix_apply, transpose_apply, id, h]
  split_ifs
  · rfl
  · congr 2
    ring

/-- Transposition commutes with mutation. -/
theorem matrixMutation_transpose (E : Matrix ι ι ℤ) (k : ι) :
    matrixMutation id E.transpose k = (matrixMutation id E k).transpose := by
  ext i j
  simp only [matrixMutation, transpose_apply, of_apply, id, or_comm (a := i = k)]
  split_ifs
  · rfl
  · congr 2
    ring

variable [Fintype ι] {d : ι → ℕ+} {F : Type*} [Field F] {P : Set F}

/-- **The vectors of the seed after a list of mutations**, and the tropical points with
non-negative coordinates there. -/
theorem exists_isChamberVectors_principalARun (hP : IsPositivePart P) (ks : List ex) :
    ∀ {E : Matrix ι ι ℤ},
      IsScaledFullRank d (E.transpose.submatrix id Subtype.val : Matrix ι ex ℤ) →
      ∀ {z : ι → F}, (∀ i, z i ∈ P) →
      ∃ v : ι → ι → ℤ,
        IsChamberVectors (fun i => principalARun E (ks.map Subtype.val) (Sum.elim z 1) (.inl i)) z
          (E.transpose.submatrix id Subtype.val : Matrix ι ex ℤ) v ∧
        ∀ q : ι → ℤ, (∀ i ∈ ex, 0 ≤ tropicalXRun E.transpose (ks.map Subtype.val) q i) →
          ∑ i, tropicalXRun E.transpose (ks.map Subtype.val) q i • v i = q := by
  induction ks with
  | nil => exact fun _ z _ => ⟨_, .refl _, fun q _ => sum_smul_single q⟩
  | cons k ks ih =>
    intro E hE z hz
    have hmut := matrixMutation_transpose_submatrix E k
    have hz1 : ∀ s : ι ⊕ ι, (Sum.elim z 1 : ι ⊕ ι → F) s ∈ P := by
      rintro (i | i)
      exacts [hz i, hP.one_mem]
    have hz' := principalAMutation_mem hP E k.1 hz1
    have hone : ∀ i, principalAMutation E k.1 (Sum.elim z 1) (.inr i) = 1 := fun i =>
      principalARun_inr_eq_one [k.1] E (fun _ => rfl) i
    set y := principalAMutation E k.1 (Sum.elim z 1) (.inl k.1) with hy
    have hupd : principalAMutation E k.1 (Sum.elim z 1) = Sum.elim (Function.update z k.1 y) 1 := by
      funext s
      rcases s with i | i
      · by_cases hi : i = k.1
        · subst hi
          simp [hy]
        · simp [principalAMutation, hi]
      · exact hone i
    have hE' := hE.matrixMutation k
    rw [hmut] at hE'
    obtain ⟨v, hv, hq⟩ := ih hE' (z := Function.update z k.1 y) fun i => by
      simpa [hupd] using hz' (.inl i)
    obtain ⟨f, hf, hsign⟩ := hv.exists_sign hE' k
    refine ⟨fun i => shearPoint k.1 (exchangeShift
      (E.transpose.submatrix id Subtype.val : Matrix ι ex ℤ) k f) (v i), ?_, fun q ha => ?_⟩
    · rw [List.map_cons, principalARun, hupd]
      refine .step k f hf (fun i => hP.ne_zero (hz i)) (hP.ne_zero (hz' (.inl k.1))) ?_ ?_ hsign
      · rw [← hy]
        simp only [principalAMutation, Sum.elim_inl, Function.update_self, Sum.elim_inr,
          Pi.one_apply, one_mul, submatrix_apply, transpose_apply, id] at hy ⊢
        rw [hy, mul_inv_cancel_left₀ (hP.ne_zero (hz _))]
      · rw [hmut]
        exact hv
    · rw [List.map_cons, tropicalXRun] at ha ⊢
      rw [matrixMutation_transpose] at ha ⊢
      have h1 := hq _ ha
      set q' := tropicalXMutation E.transpose k.1 q with hq'
      rw [← shearPoint_sum, h1]
      have hle : f * q' k.1 ≤ 0 := by
        rw [← h1, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_nonpos fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
        by_cases hi : i ∈ ex
        · exact mul_nonpos_of_nonneg_of_nonpos (ha i hi) (hsign i)
        · rw [hv.apply_eq_zero hi k, mul_zero, mul_zero]
      have hshear : q' = shearPoint k.1 (exchangeShift
          (E.transpose.submatrix id Subtype.val : Matrix ι ex ℤ) k f) q := by
        funext i
        by_cases hi : i = k.1
        · subst hi
          simp [hq', tropicalXMutation]
        · rw [hq', tropicalXMutation_eq _ _ _ hi hf (by
            simp only [hq', tropicalXMutation, if_true] at hle
            linarith), shearPoint_of_ne hi]
          simp [exchangeShift]
      rw [hshear, shearPoint_shearPoint]

/-- A run keeps the rows of fixed data of full rank. -/
theorem isScaledFullRank_foldl (ks : List ex) :
    ∀ {E : Matrix ι ι ℤ},
      IsScaledFullRank d (E.transpose.submatrix id Subtype.val : Matrix ι ex ℤ) →
      IsScaledFullRank d (((ks.map Subtype.val).foldl (matrixMutation id) E).transpose.submatrix id
        Subtype.val : Matrix ι ex ℤ) := by
  induction ks with
  | nil => exact fun h => h
  | cons k ks ih =>
    intro E hE
    have hE' := hE.matrixMutation k
    rw [matrixMutation_transpose_submatrix] at hE'
    exact ih hE'

/-- **The monomials of the rows follow a run as Poisson coordinates.** -/
theorem xMutationRun_xLift_of_mem (hP : IsPositivePart P) (ks : List ex) :
    ∀ {E : Matrix ι ι ℤ},
      IsScaledFullRank d (E.transpose.submatrix id Subtype.val : Matrix ι ex ℤ) →
      ∀ {z : ι ⊕ ι → F}, (∀ s, z s ∈ P) →
        xMutationRun E (ks.map Subtype.val) (xLift E z) =
          xLift ((ks.map Subtype.val).foldl (matrixMutation id) E)
            (principalARun E (ks.map Subtype.val) z) := by
  induction ks with
  | nil => exact fun _ _ _ => rfl
  | cons k ks ih =>
    intro E hE z hz
    have hE' := hE.matrixMutation k
    rw [matrixMutation_transpose_submatrix] at hE'
    have hkk : E k.1 k.1 = 0 := hE.apply_self k
    rw [List.map_cons, xMutationRun, xMutationValue_xLift hkk fun s => hP.ne_zero (hz s),
      principalARun, List.foldl_cons]
    exact ih hE' (principalAMutation_mem hP E k.1 hz)

omit [Field F] in
/-- **The tropical ensemble map follows a run.** -/
theorem tropicalXRun_mulVec (ks : List ex) :
    ∀ {E : Matrix ι ι ℤ},
      IsScaledFullRank d (E.transpose.submatrix id Subtype.val : Matrix ι ex ℤ) →
      ∀ m : ι → ℤ, tropicalXRun E.transpose (ks.map Subtype.val) (E.transpose *ᵥ m) =
        ((ks.map Subtype.val).foldl (matrixMutation id) E).transpose *ᵥ
          tropicalARun E.transpose (ks.map Subtype.val) m := by
  induction ks with
  | nil => exact fun _ _ => rfl
  | cons k ks ih =>
    intro E hE m
    have hE' := hE.matrixMutation k
    rw [matrixMutation_transpose_submatrix] at hE'
    have hkk : E.transpose k.1 k.1 = 0 := hE.apply_self k
    rw [List.map_cons, tropicalXRun, tropicalARun, List.foldl_cons, tropicalXMutation_mulVec hkk,
      matrixMutation_transpose]
    exact ih hE' _

end FurtherTheorems.ThetaBases
