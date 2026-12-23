/-
The Gram matrices of the simple roots of the orthosymplectic and exceptional root systems are
invertible.
-/
import Canon.Lemmas.LieSuper.Kac.RootsB
import Canon.Lemmas.LieSuper.Kac.RootsC
import Canon.Lemmas.LieSuper.Kac.RootsD
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Invertibility of the Gram matrices of the simple roots

If every element of a set or its opposite is reached from a family of `N` vectors, and the span
of the set contains `N` vectors that are orthogonal for a bilinear form and of non-zero norms,
then the Gram matrix of the family is invertible.  Applied to the root systems of the
orthosymplectic Lie superalgebras in a space with an orthogonal basis, this shows that the Gram
matrices `gramB`, `gramC`, `gramD` of their simple roots are invertible; for `gramG` and `gramF`
the determinant is computed.

## Main statements

* `LieSuperalgebraB.det_gram_ne_zero_of_orthogonal`,
  `LieSuperalgebraB.det_ne_zero_of_isReached_of_orthogonal`: the Gram matrix of a family whose
  span contains an orthogonal family of the same size, of non-zero norms, is invertible.
* `LieSuperalgebraB.det_gramB_ne_zero`, `LieSuperalgebraB.det_gramC_ne_zero`,
  `LieSuperalgebraB.det_gramD_ne_zero`, `LieSuperalgebraB.det_gramG_ne_zero`,
  `LieSuperalgebraB.det_gramF_ne_zero`: the Gram matrices of the simple roots are invertible.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- If the members of a family `u`, orthogonal for a bilinear form and of non-zero norms, lie in
the span of a family `α` with the same index set, then the Gram matrix of `α` is invertible. -/
theorem det_gram_ne_zero_of_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : LinearMap.BilinForm K V) {u α : ι → V} {c : ι → K} (hc : ∀ i, c i ≠ 0)
    (hu : ∀ i j, F (u i) (u j) = if i = j then c i else 0)
    (hspan : ∀ i, u i ∈ Submodule.span K (Set.range α)) :
    (Matrix.of fun i j => F (α i) (α j)).det ≠ 0 := by
  choose P hP using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (hspan i)
  have h1 : Matrix.diagonal c =
      Matrix.of P * (Matrix.of fun i j => F (α i) (α j)) * (Matrix.of P).transpose := by
    ext i k
    rw [Matrix.diagonal_apply, ← hu i k, ← hP i, ← hP k]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_diagonal, Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul] at h2
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hc i) h2

/-- Let every element of a set `Δ` or its opposite be reached from a family `α` of `N` vectors
whose Gram matrix is `s • G`.  If the span of `Δ` contains `N` vectors that are orthogonal for
the form and of non-zero norms, then the matrix `G` is invertible. -/
theorem det_ne_zero_of_isReached_of_orthogonal {N : ℕ} {F : LinearMap.BilinForm K V}
    {Δ : Set V} {α : Fin N → V} {G : Matrix (Fin N) (Fin N) K} {s : K}
    (hgram : ∀ i j, F (α i) (α j) = s * G i j)
    (hreach : ∀ β ∈ Δ, IsReached Δ α β ∨ IsReached Δ α (-β))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = N) {u : ι → V}
    {c : ι → K} (hc : ∀ i, c i ≠ 0) (hu : ∀ i j, F (u i) (u j) = if i = j then c i else 0)
    (hspan : ∀ i, u i ∈ Submodule.span K Δ) : G.det ≠ 0 := by
  have hΔ : Submodule.span K Δ ≤ Submodule.span K (Set.range α) := by
    refine Submodule.span_le.mpr fun β hβ => ?_
    rcases hreach β hβ with hr | hr
    · exact hr.mem_span
    · have h1 := Submodule.neg_mem _ (hr.mem_span (K := K))
      rwa [neg_neg] at h1
  have e : ι ≃ Fin N := Fintype.equivFinOfCardEq hcard
  have hdet := det_gram_ne_zero_of_orthogonal F (u := u ∘ e.symm) (α := α) (c := c ∘ e.symm)
    (fun i => hc _) (fun i j => by
      rw [Function.comp_apply, Function.comp_apply, hu, Function.comp_apply]
      simp only [EmbeddingLike.apply_eq_iff_eq])
    (fun i => hΔ (hspan _))
  have h1 : (Matrix.of fun i j => F (α i) (α j)) = s • G := by
    ext i j
    rw [Matrix.of_apply, hgram, Matrix.smul_apply, smul_eq_mul]
  rw [h1, Matrix.det_smul] at hdet
  exact right_ne_zero_of_mul hdet

variable (K)

/-- The form on the space with basis `ε_1, …, ε_m`, `δ_1, …, δ_n` for which this basis is
orthogonal, the `ε_i` of norm `1` and the `δ_k` of norm `-1`. -/
private noncomputable def frameForm (m n : ℕ) : LinearMap.BilinForm K (Fin m ⊕ Fin n → K) :=
  Matrix.toBilin' (Matrix.diagonal (Sum.elim (fun _ => 1) fun _ => -1))

/-- The values of the form `frameForm` on the vectors of its orthogonal basis. -/
private theorem frameForm_single (m n : ℕ) (p q : Fin m ⊕ Fin n) :
    frameForm K m n (Pi.single p 1) (Pi.single q 1) =
      if p = q then Sum.elim (fun _ => (1 : K)) (fun _ => -1) p else 0 := by
  rw [frameForm, Matrix.toBilin'_single, Matrix.diagonal_apply]

/-- Two sets of vectors as the sets of the vectors of degree `0` and of degree `1`. -/
private theorem exists_evenOddSets {V : Type*} (P Q : V → Prop) :
    ∃ D : ZMod 2 → Set V, (∀ v, v ∈ D 0 ↔ P v) ∧ ∀ v, v ∈ D 1 ↔ Q v :=
  ⟨fun j => if j = 0 then {v | P v} else {v | Q v},
    fun v => Iff.of_eq (congrArg (v ∈ ·) (if_pos rfl)),
    fun v => Iff.of_eq (congrArg (v ∈ ·) (if_neg one_ne_zero))⟩

/-- The Gram matrix `gramB` of the simple roots of `osp(2m + 1 | 2n)`, `n ≥ 1`, is
invertible. -/
theorem det_gramB_ne_zero (m : ℕ) {n : ℕ} (hn : 1 ≤ n) : (gramB K m n).det ≠ 0 := by
  set ε : Fin m → Fin m ⊕ Fin n → K := fun i => Pi.single (Sum.inl i) 1
  set δ : Fin n → Fin m ⊕ Fin n → K := fun k => Pi.single (Sum.inr k) 1
  obtain ⟨D, h0, h1⟩ := exists_evenOddSets
    (fun v => (∃ i j, i ≠ j ∧ (v = ε i + ε j ∨ v = ε i - ε j ∨ v = -ε i - ε j)) ∨
      (∃ i, v = ε i ∨ v = -ε i) ∨
      (∃ k l, k ≠ l ∧ (v = δ k + δ l ∨ v = δ k - δ l ∨ v = -δ k - δ l)) ∨
      ∃ k, v = (2 : K) • δ k ∨ v = -((2 : K) • δ k))
    (fun v => (∃ i k, v = ε i + δ k ∨ v = ε i - δ k ∨ v = -ε i + δ k ∨ v = -ε i - δ k) ∨
      ∃ k, v = δ k ∨ v = -δ k)
  have hεε : ∀ i j, frameForm K m n (ε i) (ε j) = if i = j then 1 else 0 := fun i j => by
    rw [frameForm_single]
    simp only [Sum.inl.injEq, Sum.elim_inl]
  have hδδ : ∀ k l, frameForm K m n (δ k) (δ l) = if k = l then -1 else 0 := fun k l => by
    rw [frameForm_single]
    simp only [Sum.inr.injEq, Sum.elim_inr]
  have hεδ : ∀ i k, frameForm K m n (ε i) (δ k) = 0 := fun i k => by
    rw [frameForm_single, if_neg (by simp)]
  have hδε : ∀ k i, frameForm K m n (δ k) (ε i) = 0 := fun k i => by
    rw [frameForm_single, if_neg (by simp)]
  obtain ⟨α, -, hgram, hreach⟩ :=
    exists_isReached_gramB m n hn (frameForm K m n) 1 ε δ hεε hδδ hεδ hδε D h0 h1
  refine det_ne_zero_of_isReached_of_orthogonal hgram hreach (ι := Fin m ⊕ Fin n)
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm])
    (u := Sum.elim ε δ) (c := Sum.elim (fun _ => 1) (fun _ => -1)) ?_ ?_ ?_
  · rintro (i | k)
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  · rintro (i | k) (j | l)
    · simp only [Sum.elim_inl, hεε, Sum.inl.injEq]
    · simp only [Sum.elim_inl, Sum.elim_inr, hεδ, reduceCtorEq, if_false]
    · simp only [Sum.elim_inl, Sum.elim_inr, hδε, reduceCtorEq, if_false]
    · simp only [Sum.elim_inr, hδδ, Sum.inr.injEq]
  · rintro (i | k)
    · exact Submodule.subset_span (Or.inl ((h0 _).mpr (Or.inr (Or.inl ⟨i, Or.inl rfl⟩))))
    · exact Submodule.subset_span (Or.inr ((h1 _).mpr (Or.inr ⟨k, Or.inl rfl⟩)))

/-- The Gram matrix `gramC` of the simple roots of `osp(2 | 2n)`, `n ≥ 1`, is invertible. -/
theorem det_gramC_ne_zero [CharZero K] {n : ℕ} (hn : 1 ≤ n) : (gramC K n).det ≠ 0 := by
  set ε : Fin 1 ⊕ Fin n → K := Pi.single (Sum.inl 0) 1
  set δ : Fin n → Fin 1 ⊕ Fin n → K := fun k => Pi.single (Sum.inr k) 1
  obtain ⟨D, h0, h1⟩ := exists_evenOddSets
    (fun v => (∃ k l, k ≠ l ∧ (v = δ k + δ l ∨ v = δ k - δ l ∨ v = -δ k - δ l)) ∨
      ∃ k, v = (2 : K) • δ k ∨ v = -((2 : K) • δ k))
    (fun v => ∃ k, v = ε + δ k ∨ v = ε - δ k ∨ v = -ε + δ k ∨ v = -ε - δ k)
  have hεε : frameForm K 1 n ε ε = 1 := by
    rw [frameForm_single, if_pos rfl, Sum.elim_inl]
  have hδδ : ∀ k l, frameForm K 1 n (δ k) (δ l) = if k = l then -1 else 0 := fun k l => by
    rw [frameForm_single]
    simp only [Sum.inr.injEq, Sum.elim_inr]
  have hεδ : ∀ k, frameForm K 1 n ε (δ k) = 0 := fun k => by
    rw [frameForm_single, if_neg (by simp)]
  have hδε : ∀ k, frameForm K 1 n (δ k) ε = 0 := fun k => by
    rw [frameForm_single, if_neg (by simp)]
  obtain ⟨α, -, hgram, hreach⟩ :=
    exists_isReached_gramC n hn (frameForm K 1 n) 1 ε δ hεε hδδ hεδ hδε D h0 h1
  have hδ : ∀ k, δ k ∈ Submodule.span K (D 0 ∪ D 1) := by
    intro k
    have h2 : (2 : K) • δ k ∈ Submodule.span K (D 0 ∪ D 1) :=
      Submodule.subset_span (Or.inl ((h0 _).mpr (Or.inr ⟨k, Or.inl rfl⟩)))
    have h3 := Submodule.smul_mem _ (2 : K)⁻¹ h2
    rwa [inv_smul_smul₀ (two_ne_zero' K)] at h3
  refine det_ne_zero_of_isReached_of_orthogonal hgram hreach (ι := Fin 1 ⊕ Fin n)
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm])
    (u := Sum.elim (fun _ => ε) δ) (c := Sum.elim (fun _ => 1) (fun _ => -1)) ?_ ?_ ?_
  · rintro (i | k)
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  · rintro (i | k) (j | l)
    · simp only [Sum.elim_inl, hεε, Subsingleton.elim i j, if_true]
    · simp only [Sum.elim_inl, Sum.elim_inr, hεδ, reduceCtorEq, if_false]
    · simp only [Sum.elim_inl, Sum.elim_inr, hδε, reduceCtorEq, if_false]
    · simp only [Sum.elim_inr, hδδ, Sum.inr.injEq]
  · rintro (i | k)
    · have h2 : ε + δ ⟨0, hn⟩ ∈ Submodule.span K (D 0 ∪ D 1) :=
        Submodule.subset_span (Or.inr ((h1 _).mpr ⟨⟨0, hn⟩, Or.inl rfl⟩))
      have h3 := Submodule.sub_mem _ h2 (hδ ⟨0, hn⟩)
      rwa [add_sub_cancel_right] at h3
    · exact hδ k

/-- The Gram matrix `gramD` of the simple roots of `osp(2m | 2n)`, `m ≥ 2`, `n ≥ 1`, is
invertible. -/
theorem det_gramD_ne_zero [CharZero K] {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (gramD K m n).det ≠ 0 := by
  set ε : Fin m → Fin m ⊕ Fin n → K := fun i => Pi.single (Sum.inl i) 1
  set δ : Fin n → Fin m ⊕ Fin n → K := fun k => Pi.single (Sum.inr k) 1
  obtain ⟨D, h0, h1⟩ := exists_evenOddSets
    (fun v => (∃ i j, i ≠ j ∧ (v = ε i + ε j ∨ v = ε i - ε j ∨ v = -ε i - ε j)) ∨
      (∃ k l, k ≠ l ∧ (v = δ k + δ l ∨ v = δ k - δ l ∨ v = -δ k - δ l)) ∨
      ∃ k, v = (2 : K) • δ k ∨ v = -((2 : K) • δ k))
    (fun v => ∃ i k, v = ε i + δ k ∨ v = ε i - δ k ∨ v = -ε i + δ k ∨ v = -ε i - δ k)
  have hεε : ∀ i j, frameForm K m n (ε i) (ε j) = if i = j then 1 else 0 := fun i j => by
    rw [frameForm_single]
    simp only [Sum.inl.injEq, Sum.elim_inl]
  have hδδ : ∀ k l, frameForm K m n (δ k) (δ l) = if k = l then -1 else 0 := fun k l => by
    rw [frameForm_single]
    simp only [Sum.inr.injEq, Sum.elim_inr]
  have hεδ : ∀ i k, frameForm K m n (ε i) (δ k) = 0 := fun i k => by
    rw [frameForm_single, if_neg (by simp)]
  have hδε : ∀ k i, frameForm K m n (δ k) (ε i) = 0 := fun k i => by
    rw [frameForm_single, if_neg (by simp)]
  obtain ⟨α, -, hgram, hreach⟩ :=
    exists_isReached_gramD m n hm hn (frameForm K m n) 1 ε δ hεε hδδ hεδ hδε D h0 h1
  have hδ : ∀ k, δ k ∈ Submodule.span K (D 0 ∪ D 1) := by
    intro k
    have h2 : (2 : K) • δ k ∈ Submodule.span K (D 0 ∪ D 1) :=
      Submodule.subset_span (Or.inl ((h0 _).mpr (Or.inr (Or.inr ⟨k, Or.inl rfl⟩))))
    have h3 := Submodule.smul_mem _ (2 : K)⁻¹ h2
    rwa [inv_smul_smul₀ (two_ne_zero' K)] at h3
  refine det_ne_zero_of_isReached_of_orthogonal hgram hreach (ι := Fin m ⊕ Fin n)
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm])
    (u := Sum.elim ε δ) (c := Sum.elim (fun _ => 1) (fun _ => -1)) ?_ ?_ ?_
  · rintro (i | k)
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  · rintro (i | k) (j | l)
    · simp only [Sum.elim_inl, hεε, Sum.inl.injEq]
    · simp only [Sum.elim_inl, Sum.elim_inr, hεδ, reduceCtorEq, if_false]
    · simp only [Sum.elim_inl, Sum.elim_inr, hδε, reduceCtorEq, if_false]
    · simp only [Sum.elim_inr, hδδ, Sum.inr.injEq]
  · rintro (i | k)
    · have h2 : ε i + δ ⟨0, hn⟩ ∈ Submodule.span K (D 0 ∪ D 1) :=
        Submodule.subset_span (Or.inr ((h1 _).mpr ⟨i, ⟨0, hn⟩, Or.inl rfl⟩))
      have h3 := Submodule.sub_mem _ h2 (hδ ⟨0, hn⟩)
      rwa [add_sub_cancel_right] at h3
    · exact hδ k

/-- The Gram matrix `gramG` of the simple roots of `G(3)` is invertible. -/
theorem det_gramG_ne_zero [CharZero K] : (gramG K).det ≠ 0 := by
  have h : (gramG K).det = 6 := by
    simp only [gramG, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
    norm_num
  rw [h]
  norm_num

/-- The matrix `gramF` of the simple roots of `F(4)` is invertible. -/
theorem det_gramF_ne_zero [CharZero K] : (gramF K).det ≠ 0 := by
  have h : (gramF K).det = 2 * 2 + -(4 * 4) := by
    simp [gramF, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  rw [h]
  norm_num

end LieSuperalgebraB
