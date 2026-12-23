import Canon.Lemmas.LinearAlgebra.IntSymplecticBasis

/-!
# Integer matrices with a given skew part

The points `e₀, …, eₙ` of `ℤⁿ` form an affine frame when the differences `eₖ - e₀` are a basis.
Then the matrices `(eⱼ - eᵢ)(eⱼ - eᵢ)ᵀ` span the symmetric matrices.  Two matrices with unimodular
skew parts differ by a change of basis and a symmetric matrix.

## Main results

* `Matrix.exists_eq_sum_vecMulVec_sub`: symmetric matrices from the squares of the differences.
* `Matrix.exists_eq_transpose_mul_add_mul`: a matrix with unimodular skew part, from another one.
-/

open scoped Matrix

namespace Matrix

variable {n : ℕ}

/-- A sum over all pairs lies in a subgroup which contains the terms on the diagonal and the sums of
the terms at opposite pairs. -/
theorem sum_sum_mem_of_add_swap {ι A : Type*} [AddCommGroup A] (S : AddSubgroup A) (f : ι → ι → A)
    (hd : ∀ i, f i i ∈ S) (hf : ∀ i j, f i j + f j i ∈ S) (s : Finset ι) :
    ∑ i ∈ s, ∑ j ∈ s, f i j ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h : ∑ i ∈ insert a s, ∑ j ∈ insert a s, f i j =
        f a a + ∑ j ∈ s, (f a j + f j a) + ∑ i ∈ s, ∑ j ∈ s, f i j := by
      simp only [Finset.sum_insert ha, Finset.sum_add_distrib]
      abel
    rw [h]
    exact S.add_mem (S.add_mem (hd a) (S.sum_mem fun j _ => hf a j)) ih

/-- **Squares of differences.**  If the differences `E (k + 1) - E 0` are a basis of `ℤⁿ`, every
symmetric matrix is a combination of the matrices `(E j - E i) (E j - E i)ᵀ` for `i < j`. -/
theorem exists_eq_sum_vecMulVec_sub {E : Fin (n + 1) → Fin n → ℤ}
    (hE : IsUnit (of fun k l : Fin n => E k.succ l - E 0 l).det)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : Mᵀ = M) :
    ∃ t : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → ℤ,
      M = ∑ p, t p • vecMulVec (E p.1.2 - E p.1.1) (E p.1.2 - E p.1.1) := by
  set v : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → Matrix (Fin n) (Fin n) ℤ :=
    fun p => vecMulVec (E p.1.2 - E p.1.1) (E p.1.2 - E p.1.1)
  suffices h : M ∈ Submodule.span ℤ (Set.range v) by
    obtain ⟨t, ht⟩ := Submodule.mem_span_range_iff_exists_fun ℤ |>.1 h
    exact ⟨t, ht.symm⟩
  set W : Matrix (Fin n) (Fin n) ℤ := of fun k l => E k.succ l - E 0 l
  set N := W⁻¹ᵀ * M * W⁻¹ with hN
  have hNt : ∀ i j, N j i = N i j := fun i j => by
    have h : Nᵀ = N := by
      rw [hN, transpose_mul, transpose_mul, hM, transpose_transpose, Matrix.mul_assoc]
    exact congrFun (congrFun h i) j
  have hMN : M = ∑ i, ∑ j, N i j • vecMulVec (W i) (W j) := by
    have h : M = Wᵀ * N * W := by
      rw [hN, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hE,
        Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul _ hE, transpose_one,
        Matrix.one_mul]
    ext a b
    rw [h, mul_apply]
    simp only [mul_apply, transpose_apply, Finset.sum_mul, Matrix.sum_apply, smul_apply,
      vecMulVec_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hmem : ∀ i j, i ≠ j →
      vecMulVec (E j - E i) (E j - E i) ∈ Submodule.span ℤ (Set.range v) := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Submodule.subset_span ⟨⟨(i, j), h⟩, rfl⟩
    · refine Submodule.subset_span ⟨⟨(j, i), h⟩, ?_⟩
      rw [← neg_sub (E i), neg_vecMulVec, vecMulVec_neg, neg_neg]
  have hW : ∀ i, vecMulVec (W i) (W i) ∈ Submodule.span ℤ (Set.range v) := fun i =>
    hmem 0 i.succ (Fin.succ_ne_zero i).symm
  rw [hMN]
  refine sum_sum_mem_of_add_swap (Submodule.span ℤ (Set.range v)).toAddSubgroup
    (fun i j => N i j • vecMulVec (W i) (W j)) (fun i => Submodule.smul_mem _ _ (hW i))
    (fun i j => ?_) Finset.univ
  by_cases hij : i = j
  · subst hij
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hW i)) (Submodule.smul_mem _ _ (hW i))
  · have h : N i j • vecMulVec (W i) (W j) + N j i • vecMulVec (W j) (W i) =
        N i j • (vecMulVec (W i) (W i) + vecMulVec (W j) (W j) -
          vecMulVec (E j.succ - E i.succ) (E j.succ - E i.succ)) := by
      rw [hNt i j]
      ext a b
      simp only [W, add_apply, sub_apply, smul_apply, vecMulVec_apply, of_apply, smul_eq_mul,
        Pi.sub_apply]
      ring
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _ (hW i) (hW j))
      (hmem _ _ fun h => hij (Fin.succ_injective _ h)))

/-- **Matrices with unimodular skew parts** of one size differ by a change of basis and a symmetric
matrix. -/
theorem exists_eq_transpose_mul_add_mul {S V : Matrix (Fin n) (Fin n) ℤ}
    (hS : IsUnit (S - Sᵀ).det) (hV : IsUnit (V - Vᵀ).det) :
    ∃ P M : Matrix (Fin n) (Fin n) ℤ, IsUnit P.det ∧ Mᵀ = M ∧ V = Pᵀ * (S + M) * P := by
  obtain ⟨P, hP, h⟩ := exists_transpose_mul_mul_eq_of_skew_unimodular
    (show (S - Sᵀ)ᵀ = -(S - Sᵀ) by rw [transpose_sub, transpose_transpose, neg_sub])
    (show (V - Vᵀ)ᵀ = -(V - Vᵀ) by rw [transpose_sub, transpose_transpose, neg_sub]) hS hV
  have hPt : P⁻¹ᵀ * Pᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv _ hP, transpose_one]
  have hPt' : Pᵀ * P⁻¹ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul _ hP, transpose_one]
  refine ⟨P, P⁻¹ᵀ * V * P⁻¹ - S, hP, ?_, ?_⟩
  · have h1 : P⁻¹ᵀ * (V - Vᵀ) * P⁻¹ = S - Sᵀ := by
      rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPt, Matrix.one_mul, Matrix.mul_assoc,
        mul_nonsing_inv _ hP, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul] at h1
    rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
    exact (sub_eq_sub_iff_sub_eq_sub.1 h1).symm
  · rw [add_sub_cancel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPt', Matrix.one_mul,
      Matrix.mul_assoc, nonsing_inv_mul _ hP, Matrix.mul_one]

end Matrix
