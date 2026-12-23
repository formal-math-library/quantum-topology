/-
The least and the largest stretch of subspaces bound the singular values.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Singular values and subspaces

The principle of Courant and Fischer for the singular values of a linear map between Euclidean
spaces: a subspace of large dimension that is stretched by at least `c`, or a subspace of small
codimension that is stretched by at most `c`, bounds a singular value.

## Main results

* `FurtherNotions.Anosov.le_singularValues`
* `FurtherNotions.Anosov.singularValues_le`
-/

open Module InnerProductSpace

namespace FurtherNotions.Anosov

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two subspaces whose dimensions add up to more than that of the space have a common non-zero
vector. -/
theorem exists_ne_zero_mem_inf [FiniteDimensional ℝ E] {U W : Submodule ℝ E}
    (h : finrank ℝ E < finrank ℝ U + finrank ℝ W) : ∃ x ∈ U, x ∈ W ∧ x ≠ 0 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
  have h2 := (U ⊔ W).finrank_le
  have h3 : 0 < finrank ℝ (U ⊓ W : Submodule ℝ E) := by omega
  have := finrank_pos_iff.1 h3
  obtain ⟨x, hx⟩ := exists_ne (0 : (U ⊓ W : Submodule ℝ E))
  exact ⟨x, x.2.1, x.2.2, fun h => hx (Subtype.ext h)⟩

variable {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) {s : Finset (Fin n)}

/-- The span of a part of an orthonormal basis has its number of elements as dimension. -/
theorem finrank_span_orthonormalBasis (s : Finset (Fin n)) :
    finrank ℝ (Submodule.span ℝ (e '' s)) = s.card := by
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card (e.orthonormal.linearIndependent.comp _ Subtype.val_injective)).trans
    (by simp)

/-- The other coordinates vanish on the span of a part of an orthonormal basis. -/
theorem inner_eq_zero_of_mem_span {x : E} (hx : x ∈ Submodule.span ℝ (e '' s)) {i : Fin n}
    (hi : i ∉ s) : inner ℝ (e i) x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    rw [e.inner_eq_ite, if_neg]
    rintro rfl
    exact hi hj
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
  | smul a y _ hy => rw [real_inner_smul_right, hy, mul_zero]

end

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F)

/-- There is an orthonormal basis in which the squared length of `T x` is the sum of the squares of
the coordinates of `x` times the squares of the singular values. -/
theorem exists_orthonormalBasis_norm_sq {n : ℕ} (hn : finrank ℝ E = n) :
    ∃ e : OrthonormalBasis (Fin n) ℝ E, ∀ x,
      ‖T x‖ ^ 2 = ∑ i : Fin n, T.singularValues i ^ 2 * inner ℝ (e i) x ^ 2 := by
  have hT := T.isSymmetric_adjoint_comp_self
  refine ⟨hT.eigenvectorBasis hn, fun x => ?_⟩
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
    ← (hT.eigenvectorBasis hn).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hT, hT.apply_eigenvectorBasis, real_inner_smul_left, ← T.sq_singularValues_fin hn,
    real_inner_comm]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- On some subspace of codimension at most `k` the map `T` stretches by at most its `k`-th singular
value. -/
theorem exists_submodule_norm_le (k : ℕ) : ∃ W : Submodule ℝ E, finrank ℝ E ≤ finrank ℝ W + k ∧
    ∀ x ∈ W, ‖T x‖ ≤ T.singularValues k * ‖x‖ := by
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E = n := ⟨_, rfl⟩
  obtain hkn | hkn := le_or_gt n k
  · exact ⟨⊥, by omega, by simp +contextual⟩
  obtain ⟨e, he⟩ := exists_orthonormalBasis_norm_sq T hn
  refine ⟨Submodule.span ℝ (e '' (Finset.Ici (⟨k, hkn⟩ : Fin n))), ?_, fun x hx => ?_⟩
  · rw [finrank_span_orthonormalBasis, Fin.card_Ici, hn]
    simp only
    omega
  refine le_of_sq_le_sq ?_ (mul_nonneg (T.singularValues_nonneg k) (norm_nonneg x))
  rw [he, mul_pow, ← e.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  by_cases hi : k ≤ i
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (T.singularValues_nonneg i) (T.singularValues_antitone hi) 2) (sq_nonneg _)
  · rw [inner_eq_zero_of_mem_span e hx (by simpa [Fin.le_def] using hi)]
    simp

/-- On some subspace of dimension more than `k` the map `T` stretches by at least its `k`-th
singular value. -/
theorem exists_submodule_le_norm {k : ℕ} (hk : k < finrank ℝ E) : ∃ W : Submodule ℝ E,
    k < finrank ℝ W ∧ ∀ x ∈ W, T.singularValues k * ‖x‖ ≤ ‖T x‖ := by
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E = n := ⟨_, rfl⟩
  have hkn : k < n := hn ▸ hk
  obtain ⟨e, he⟩ := exists_orthonormalBasis_norm_sq T hn
  refine ⟨Submodule.span ℝ (e '' (Finset.Iic (⟨k, hkn⟩ : Fin n))), ?_, fun x hx => ?_⟩
  · rw [finrank_span_orthonormalBasis, Fin.card_Iic]
    exact Nat.lt_succ_self k
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [he, mul_pow, ← e.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  by_cases hi : i ≤ k
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (T.singularValues_nonneg k) (T.singularValues_antitone hi) 2) (sq_nonneg _)
  · rw [inner_eq_zero_of_mem_span e hx (by simpa [Fin.le_def] using hi)]
    simp

/-- If `T` stretches a subspace of dimension more than `k` by at least `c`, then its `k`-th singular
value is at least `c`. -/
theorem le_singularValues {W : Submodule ℝ E} {k : ℕ} (hk : k < finrank ℝ W) {c : ℝ}
    (h : ∀ x ∈ W, c * ‖x‖ ≤ ‖T x‖) : c ≤ T.singularValues k := by
  obtain ⟨W', hW', h'⟩ := exists_submodule_norm_le T k
  obtain ⟨x, hxW, hx, hx0⟩ := exists_ne_zero_mem_inf (U := W) (W := W') (by omega)
  exact le_of_mul_le_mul_right ((h x hxW).trans (h' x hx)) (norm_pos_iff.2 hx0)

/-- If `T` stretches a subspace of codimension at most `k` by at most `c`, then its `k`-th singular
value is at most `c`. -/
theorem singularValues_le {W : Submodule ℝ E} {k : ℕ} (hk : finrank ℝ E ≤ finrank ℝ W + k) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x ∈ W, ‖T x‖ ≤ c * ‖x‖) : T.singularValues k ≤ c := by
  obtain hkn | hkn := le_or_gt (finrank ℝ E) k
  · rwa [T.singularValues_of_finrank_le hkn]
  obtain ⟨W', hW', h'⟩ := exists_submodule_le_norm T hkn
  obtain ⟨x, hxW, hx, hx0⟩ := exists_ne_zero_mem_inf (U := W) (W := W') (by omega)
  exact le_of_mul_le_mul_right ((h' x hx).trans (h x hxW)) (norm_pos_iff.2 hx0)

end FurtherNotions.Anosov
