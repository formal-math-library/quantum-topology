/-
The sign of a matrix with matched kernels and one more row and column.
-/
import Canon.Lemmas.Kuperberg.KernelSign

/-!
# One more row and column

A matrix with matched kernels gets one more row and one more column, which meet in the number `e`
and are zero otherwise. The sign of the new matrix is that of the old one times the sign of `e`.

## Main results

* `AdditionalLemmas.Hennings.hasKernelSign_cons_iff`: the sign of the new matrix.
-/

open Matrix Kuperberg

namespace AdditionalLemmas.Hennings

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of a block as that of the whole matrix with unit vectors in the other rows. -/
theorem det_toSquareBlockProp_eq (D : Matrix ι ι ℝ) (K : Finset ι) :
    (D.toSquareBlockProp (· ∉ K)).det =
      (Matrix.of fun i j => if i ∈ K then (1 : Matrix ι ι ℝ) i j else D i j).det := by
  set E := Matrix.of fun i j => if i ∈ K then (1 : Matrix ι ι ℝ) i j else D i j with hE
  have h0 : ∀ i ∈ K, ∀ j ∉ K, E i j = 0 := fun i hi j hj => by
    rw [hE, Matrix.of_apply, if_pos hi, Matrix.one_apply_ne (ne_of_mem_of_not_mem hi hj)]
  have h1 : E.toSquareBlockProp (· ∈ K) = 1 := by
    ext i j
    show E i j = _
    rw [hE, Matrix.of_apply, if_pos i.2, Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.ext_iff]
  have h2 : E.toSquareBlockProp (· ∉ K) = D.toSquareBlockProp (· ∉ K) := by
    ext i j
    show E i j = D i j
    rw [hE, Matrix.of_apply, if_neg i.2]
  rw [Matrix.twoBlockTriangular_det' E (· ∈ K) h0, h1, h2]
  convert (one_mul _).symm
  convert! Matrix.det_one

variable {g : ℕ}

/-- The determinant of a matrix whose first row has only a first entry. -/
theorem det_succ_of_row {A' : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (h : ∀ j : Fin g, A' 0 j.succ = 0) :
    A'.det = A' 0 0 * (A'.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => by simp [h]]
  simp [Fin.succAbove_zero]

/-- **The sign of a matrix with one more row and column.** The new row and the new column meet in
the number `e` and are zero otherwise, and every pair of the new matching is one of the old matching
after its first coefficients are dropped. -/
theorem hasKernelSign_cons_iff {A : Matrix (Fin g) (Fin g) ℝ}
    {A' : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} {N : Submodule ℝ ((Fin g → ℝ) × (Fin g → ℝ))}
    {N' : Submodule ℝ ((Fin (g + 1) → ℝ) × (Fin (g + 1) → ℝ))} (h : MatchesKernels A N)
    (h' : MatchesKernels A' N') (h00 : A' 0 0 ≠ 0) (h0 : ∀ j : Fin g, A' 0 j.succ = 0)
    (h1 : ∀ i : Fin g, A' i.succ 0 = 0) (h2 : A'.submatrix Fin.succ Fin.succ = A)
    (hN : ∀ p ∈ N', p.1 0 = 0 → p.2 0 = 0 → (Fin.tail p.1, Fin.tail p.2) ∈ N) {η : ℝ} :
    HasKernelSign A' N' η ↔ HasKernelSign A N (η * A' 0 0) := by
  obtain ⟨K, U, V, hU, hV, hK, hb⟩ := h.exists_bases
  let B : Matrix (Fin g) (Fin g) ℝ → Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ := fun U =>
    Matrix.of (Fin.cons (Pi.single 0 1) fun i => Fin.cons 0 (U i))
  have hB00 : ∀ U, B U 0 0 = 1 := fun U => by simp [B]
  have hB0 : ∀ U (j : Fin g), B U 0 j.succ = 0 := fun U j => by simp [B]
  have hB1 : ∀ U (i : Fin g), B U i.succ 0 = 0 := fun U j => by simp [B]
  have hBs : ∀ U (i j : Fin g), B U i.succ j.succ = U i j := fun U i j => by simp [B]
  have hdet : ∀ U, (B U).det = U.det := fun U => by
    rw [det_succ_of_row (hB0 U), hB00, one_mul]
    exact congrArg Matrix.det (Matrix.ext fun i j => hBs U i j)
  have hA : ∀ i j : Fin g, A' i.succ j.succ = A i j := fun i j => congrFun (congrFun h2 i) j
  -- the kernels of the new matrix
  have hK' : ∀ i ∈ K.map (Fin.succEmb g), (B U i, B V i) ∈ N' := fun i hi => by
    obtain ⟨i, hi', rfl⟩ := Finset.mem_map.1 hi
    have h3 : B U i.succ ᵥ* A' = 0 := by
      have h4 := h.vecMul_fst _ (hK i hi')
      funext j
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, hB1, zero_mul, zero_add, Pi.zero_apply]
      cases j using Fin.cases with
      | zero => exact Finset.sum_eq_zero fun k _ => by rw [h1, mul_zero]
      | succ j =>
        refine (Finset.sum_congr rfl fun k _ => ?_).trans (congrFun h4 j)
        rw [hBs, hA]
    obtain ⟨v, hv⟩ := h'.exists_mem _ h3
    have hv0 : v 0 = 0 := by
      have h4 := congrFun (h'.mulVec_snd _ hv) 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        Finset.sum_eq_zero fun k _ => by rw [h0, zero_mul], add_zero, Pi.zero_apply] at h4
      exact (mul_eq_zero.1 h4).resolve_left h00
    have h5 := N.sub_mem (hN _ hv (hB1 U i) hv0) (hK i hi')
    have h6 : Fin.tail v = V i := sub_eq_zero.1 ((h.fst_eq_zero_iff _ h5).1
      (sub_eq_zero.2 (funext fun j => hBs U i j)))
    have h7 : v = B V i.succ := funext fun j => by
      cases j using Fin.cases with
      | zero => rw [hv0, hB1]
      | succ j => rw [hBs, ← h6]; rfl
    exact h7 ▸ hv
  -- the rest of the new matrix
  have hD : ∀ i j, (B U * A' * (B V)ᵀ) i j = ∑ k, ∑ l, B U i k * A' k l * B V j l := fun i j => by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply]
    exact Finset.sum_comm
  have hD00 : (B U * A' * (B V)ᵀ) 0 0 = A' 0 0 := by
    simp [hD, Fin.sum_univ_succ, hB00, hB0]
  have hD0 : ∀ j : Fin g, (B U * A' * (B V)ᵀ) 0 j.succ = 0 := fun j => by
    simp [hD, Fin.sum_univ_succ, hB00, hB0, hB1, h0]
  have hDs : ∀ i j : Fin g, (B U * A' * (B V)ᵀ) i.succ j.succ = (U * A * Vᵀ) i j := fun i j => by
    rw [hD, Matrix.mul_apply]
    simp only [Fin.sum_univ_succ, hB1, hBs, hA, zero_mul, mul_zero, Finset.sum_const_zero,
      zero_add, Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply]
    exact Finset.sum_comm
  have hblock : ((B U * A' * (B V)ᵀ).toSquareBlockProp (· ∉ K.map (Fin.succEmb g))).det =
      A' 0 0 * ((U * A * Vᵀ).toSquareBlockProp (· ∉ K)).det := by
    have h3 : (0 : Fin (g + 1)) ∉ K.map (Fin.succEmb g) := by simp
    rw [det_toSquareBlockProp_eq, det_toSquareBlockProp_eq, det_succ_of_row fun j => by
      rw [Matrix.of_apply, if_neg h3, hD0], Matrix.of_apply, if_neg h3, hD00]
    congr 2
    ext i j
    simp [hDs, Matrix.one_apply]
  have hx : U.det * V.det * ((U * A * Vᵀ).toSquareBlockProp (· ∉ K)).det ≠ 0 :=
    mul_ne_zero (mul_ne_zero hU hV) hb
  set x := U.det * V.det * ((U * A * Vᵀ).toSquareBlockProp (· ∉ K)).det with hxdef
  have hx' : (B U).det * (B V).det *
      ((B U * A' * (B V)ᵀ).toSquareBlockProp (· ∉ K.map (Fin.succEmb g))).det = A' 0 0 * x := by
    rw [hdet, hdet, hblock, hxdef]
    ring
  have key : ∀ η, HasKernelSign A N η ↔ 0 < x * η := fun η =>
    ⟨h.mul_pos_of_hasKernelSign (MatchesKernels.hasKernelSign_of_pos hK (mul_self_pos.2 hx)),
      fun hη => MatchesKernels.hasKernelSign_of_pos hK (by rwa [mul_comm])⟩
  have key' : ∀ η, HasKernelSign A' N' η ↔ 0 < A' 0 0 * x * η := fun η =>
    ⟨h'.mul_pos_of_hasKernelSign (MatchesKernels.hasKernelSign_of_pos hK' (by
      rw [hx']
      exact mul_self_pos.2 (mul_ne_zero h00 hx))),
      fun hη => MatchesKernels.hasKernelSign_of_pos hK' (by rwa [hx', mul_comm])⟩
  rw [key, key', show A' 0 0 * x * η = x * (η * A' 0 0) by ring]

end AdditionalLemmas.Hennings
