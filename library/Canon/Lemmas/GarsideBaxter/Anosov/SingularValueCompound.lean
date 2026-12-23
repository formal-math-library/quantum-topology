/-
Singular values and compounds.
-/
import Canon.Lemmas.SUnitEquation.CompoundAlgebra
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Singular values and compounds

The squared singular values of a real matrix `A` are the diagonal of `(AV)ᵀ (AV)` for some
orthogonal `V`.  Taking compounds, the products of the squared singular values over the
`q`-element index sets are the diagonal of the same expression for the `q`-th compound.  So a
bound for the compound on a hyperplane bounds the ratio of two consecutive singular values.

## Main statements

* `GarsideBaxter.Anosov.exists_orthogonal_transpose_mul_eq_diagonal`: the orthogonal matrix `V`.
* `GarsideBaxter.Anosov.singularValue_sq_mul_sumSq_le`: the bound for the ratio of two consecutive
  singular values.
-/

open Matrix Finset

namespace GarsideBaxter.Anosov

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- The sum of the squares of the entries of a matrix. -/
def sumSq (M : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, M i j ^ 2

/-- The sum of the squares of the entries is non-negative. -/
theorem sumSq_nonneg (M : Matrix ι κ ℝ) : 0 ≤ sumSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A matrix increases squared lengths by a factor at most the sum of the squares of its entries. -/
theorem dotProduct_mulVec_self_le (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ sumSq M * (x ⬝ᵥ x) := by
  simp only [dotProduct, mulVec, sumSq, ← sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The sum of the squares of the entries is submultiplicative. -/
theorem sumSq_mul_le (M : Matrix ι κ ℝ) (N : Matrix κ μ ℝ) :
    sumSq (M * N) ≤ sumSq M * sumSq N := by
  have h : sumSq N = ∑ k, (fun j => N j k) ⬝ᵥ fun j => N j k := by
    simp only [sumSq, dotProduct, ← sq]
    exact Finset.sum_comm
  rw [h, Finset.mul_sum]
  calc sumSq (M * N) = ∑ k, (M *ᵥ fun j => N j k) ⬝ᵥ (M *ᵥ fun j => N j k) := by
        simp only [sumSq, dotProduct, ← sq]
        exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun k _ => dotProduct_mulVec_self_le M _

/-- The sum of the squares of the entries is the trace of `Mᵀ * M`. -/
theorem sumSq_eq_trace (M : Matrix ι κ ℝ) : sumSq M = (Mᵀ * M).trace := by
  simp only [sumSq, Matrix.trace, Matrix.diag, mul_apply, transpose_apply, ← sq]
  exact Finset.sum_comm

/-- A real square matrix becomes one with orthogonal columns, of squared lengths its squared
singular values in decreasing order, after multiplication by some orthogonal matrix. -/
theorem exists_orthogonal_transpose_mul_eq_diagonal {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ∃ V : Matrix (Fin m) (Fin m) ℝ, Vᵀ * V = 1 ∧ (A * V)ᵀ * (A * V) =
      diagonal fun i : Fin m => (toEuclideanLin A).singularValues i ^ 2 := by
  set T := toEuclideanLin A
  have hT := T.isSymmetric_adjoint_comp_self
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  set e := hT.eigenvectorBasis hn with he
  refine ⟨Matrix.of fun i j => (e j).ofLp i, ?_, ?_⟩
  · ext i j
    rw [mul_apply, one_apply, ← e.inner_eq_ite i j, PiLp.inner_apply]
    simp [mul_comm]
  · ext i j
    have h : ((A * Matrix.of fun i j => (e j).ofLp i)ᵀ *
        (A * Matrix.of fun i j => (e j).ofLp i)) i j = inner ℝ (T (e i)) (T (e j)) := by
      have hc : ∀ r c, (A * Matrix.of fun i j => (e j).ofLp i) r c = (T (e c)).ofLp r :=
        fun r c => rfl
      rw [PiLp.inner_apply, mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [transpose_apply, hc, hc]
      simp [mul_comm]
    rw [h, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, he,
      hT.apply_eigenvectorBasis, real_inner_smul_right, ← he, e.inner_eq_ite,
      diagonal_apply]
    split_ifs with hij
    · subst hij
      simp [T.sq_singularValues_fin hn]
    · simp

/-- The matrix of the minors of a diagonal matrix is diagonal, with the products of the entries. -/
theorem minors_diagonal {α : Type*} [LinearOrder α] {q : ℕ} (d : α → ℝ) :
    SUnitEquation.minors q (diagonal d) =
      diagonal fun s : SUnitEquation.Sub α q => ∏ i ∈ s.1, d i := by
  ext s t
  rw [SUnitEquation.minors, diagonal_apply]
  split_ifs with hst
  · subst hst
    rw [submatrix_diagonal _ _ (s.1.orderEmbOfFin s.2).injective, det_diagonal]
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s.1 s.2]
    rw [Finset.prod_map]
    rfl
  · obtain ⟨i, his, hit⟩ : ∃ i ∈ s.1, i ∉ t.1 := by
      by_contra h
      push Not at h
      exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [s.2, t.2])))
    obtain ⟨a, rfl⟩ : i ∈ Set.range (s.1.orderEmbOfFin s.2) := by
      rwa [Finset.range_orderEmbOfFin]
    refine det_eq_zero_of_row_eq_zero a fun b => ?_
    rw [submatrix_apply, diagonal_apply_ne]
    exact fun h => hit (h ▸ Finset.orderEmbOfFin_mem t.1 t.2 b)

/-- **Consecutive singular values from compounds.**  If the compound of order `k + 1` of `A`
shrinks the vectors orthogonal to `b` to squared length at most `ε` times theirs, then
`σ_(k+1)² ‖C‖² ≤ N ε σ_k²`, where `‖C‖` is the Frobenius norm of the compound and `N` its size. -/
theorem singularValue_sq_mul_sumSq_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {k : ℕ}
    (hk : k + 1 < m) {ε : ℝ} (b : SUnitEquation.Sub (Fin m) (k + 1) → ℝ)
    (hb : ∀ x, b ⬝ᵥ x = 0 →
      (SUnitEquation.compound (k + 1) A *ᵥ x) ⬝ᵥ (SUnitEquation.compound (k + 1) A *ᵥ x) ≤
        ε * (x ⬝ᵥ x)) :
    (toEuclideanLin A).singularValues (k + 1) ^ 2 * sumSq (SUnitEquation.compound (k + 1) A) ≤
      Fintype.card (SUnitEquation.Sub (Fin m) (k + 1)) * ε *
        (toEuclideanLin A).singularValues k ^ 2 := by
  classical
  obtain ⟨V, hV, hAV⟩ := exists_orthogonal_transpose_mul_eq_diagonal A
  set σ := fun i : ℕ => (toEuclideanLin A).singularValues i
  set C := SUnitEquation.compound (k + 1) A
  set W := SUnitEquation.compound (k + 1) V
  have hW : Wᵀ * W = 1 := by
    change (SUnitEquation.minors (k + 1) V)ᵀ * SUnitEquation.minors (k + 1) V = 1
    rw [← SUnitEquation.minors_transpose, ← SUnitEquation.minors_mul, hV,
      SUnitEquation.minors_one]
  let p : SUnitEquation.Sub (Fin m) (k + 1) → ℝ := fun s => ∏ i ∈ s.1, σ i ^ 2
  have hCW : (C * W)ᵀ * (C * W) = diagonal p := by
    change (SUnitEquation.minors (k + 1) A * SUnitEquation.minors (k + 1) V)ᵀ *
      (SUnitEquation.minors (k + 1) A * SUnitEquation.minors (k + 1) V) = _
    rw [← SUnitEquation.minors_mul, ← SUnitEquation.minors_transpose,
      ← SUnitEquation.minors_mul, hAV, minors_diagonal]
  have hp : ∀ s, 0 ≤ p s := fun s => Finset.prod_nonneg fun i _ => sq_nonneg _
  -- the two leading index sets
  have hσ : ∀ {i j : ℕ}, i ≤ j → σ j ^ 2 ≤ σ i ^ 2 := fun h =>
    pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
      ((toEuclideanLin A).singularValues_antitone h) 2
  let a : Fin m := ⟨k, by omega⟩
  let a' : Fin m := ⟨k + 1, hk⟩
  let s₁ : SUnitEquation.Sub (Fin m) (k + 1) := ⟨Finset.Iic a, Fin.card_Iic a⟩
  let s₂ : SUnitEquation.Sub (Fin m) (k + 1) :=
    ⟨insert a' (Finset.Iio a), by
      rw [Finset.card_insert_of_notMem (by simp [Fin.lt_def, a, a']), Fin.card_Iio]⟩
  set P := ∏ i ∈ Finset.Iio a, σ i ^ 2
  have hp₁ : p s₁ = σ k ^ 2 * P := by
    change ∏ i ∈ Finset.Iic a, σ i ^ 2 = _
    rw [← Finset.Iio_insert, Finset.prod_insert (by simp)]
  have hp₂ : p s₂ = σ (k + 1) ^ 2 * P := by
    change ∏ i ∈ insert a' (Finset.Iio a), σ i ^ 2 = _
    rw [Finset.prod_insert (by simp [Fin.lt_def, a, a'])]
  have hne : s₁ ≠ s₂ := fun h => by
    have h' : a' ∈ Finset.Iic a := by
      rw [show Finset.Iic a = insert a' (Finset.Iio a) from congrArg Subtype.val h]
      simp
    simp [Fin.le_def, a, a'] at h'
  -- the first index set gives the largest product
  have hle : ∀ s, p s ≤ p s₁ := by
    intro s
    have e₁ : p s = ∏ j : Fin (k + 1), σ (s.1.orderEmbOfFin s.2 j : Fin m) ^ 2 := by
      change ∏ i ∈ s.1, σ i ^ 2 = _
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s.1 s.2]
      rw [Finset.prod_map]
      rfl
    have e₂ : p s₁ = ∏ j : Fin (k + 1), σ j ^ 2 := by
      change ∏ i ∈ Finset.Iic a, σ i ^ 2 = _
      rw [show Finset.Iic a = (Finset.univ : Finset (Fin (k + 1))).map
        (Fin.castLEEmb (by omega)) by
          refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by simp [Fin.card_Iic, a])).symm
          obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
          simp [Fin.le_def, a]; omega, Finset.prod_map]
      rfl
    rw [e₁, e₂]
    refine Finset.prod_le_prod (fun j _ => sq_nonneg _) fun j _ => hσ ?_
    simpa [Finset.card_map] using Finset.card_le_card (t := Finset.Iio (s.1.orderEmbOfFin s.2 j))
      (s := (Finset.Iio j).map (s.1.orderEmbOfFin s.2).toEmbedding) fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
        simpa using hy
  have hsum : sumSq C ≤ Fintype.card (SUnitEquation.Sub (Fin m) (k + 1)) * p s₁ := by
    have : sumSq C = ∑ s, p s := by
      rw [sumSq_eq_trace, ← Matrix.trace_diagonal p, ← hCW, transpose_mul,
        Matrix.mul_assoc, trace_mul_comm Wᵀ, ← Matrix.mul_assoc Cᵀ, Matrix.mul_assoc (Cᵀ * C),
        mul_eq_one_comm.1 hW, Matrix.mul_one]
    rw [this, ← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun s _ => hle s
  have hsecond : p s₂ ≤ ε := by
    obtain ⟨x, hx0, hx⟩ : ∃ x : SUnitEquation.Sub (Fin m) (k + 1) → ℝ,
        (x s₁ ≠ 0 ∨ x s₂ ≠ 0) ∧ (∀ s, s ≠ s₁ → s ≠ s₂ → x s = 0) ∧ b ⬝ᵥ (W *ᵥ x) = 0 := by
      have key : ∀ α β : ℝ, b ⬝ᵥ (W *ᵥ (Pi.single s₁ α + Pi.single s₂ β)) =
          α * (b ᵥ* W) s₁ + β * (b ᵥ* W) s₂ := by
        intro α β
        rw [dotProduct_mulVec, dotProduct_add, dotProduct_single, dotProduct_single]
        ring
      by_cases h : (b ᵥ* W) s₁ = 0 ∧ (b ᵥ* W) s₂ = 0
      · refine ⟨Pi.single s₁ 1 + Pi.single s₂ 0, ?_, ?_, ?_⟩
        · simp
        · intro s h1 h2; simp [h1]
        · rw [key, h.1, h.2]; ring
      · refine ⟨Pi.single s₁ ((b ᵥ* W) s₂) + Pi.single s₂ (-(b ᵥ* W) s₁), ?_, ?_, ?_⟩
        · rw [not_and_or] at h
          rcases h with h | h
          · exact Or.inr (by simp [Pi.single_eq_of_ne hne.symm, h])
          · exact Or.inl (by simp [Pi.single_eq_of_ne hne, h])
        · intro s h1 h2; simp [h1, h2]
        · rw [key]; ring
    have hlen : (W *ᵥ x) ⬝ᵥ (W *ᵥ x) = x ⬝ᵥ x := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hW, one_mulVec]
    have hCx : (C *ᵥ (W *ᵥ x)) ⬝ᵥ (C *ᵥ (W *ᵥ x)) = ∑ s, p s * x s ^ 2 := by
      rw [mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hCW]
      exact Finset.sum_congr rfl fun s _ => by rw [mulVec_diagonal]; ring
    have h1 := hb _ hx.2
    rw [hCx, hlen] at h1
    have h2 : p s₂ * (x ⬝ᵥ x) ≤ ∑ s, p s * x s ^ 2 := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← sq]
      rcases eq_or_ne s s₁ with rfl | hs1
      · exact mul_le_mul_of_nonneg_right (hle s₂) (sq_nonneg _)
      rcases eq_or_ne s s₂ with rfl | hs2
      · exact le_rfl
      · simp [hx.1 s hs1 hs2]
    have hpos : 0 < x ⬝ᵥ x := by
      rw [dotProduct]
      rcases hx0 with h | h
      · exact Finset.sum_pos' (fun s _ => mul_self_nonneg _)
          ⟨s₁, Finset.mem_univ _, mul_self_pos.2 h⟩
      · exact Finset.sum_pos' (fun s _ => mul_self_nonneg _)
          ⟨s₂, Finset.mem_univ _, mul_self_pos.2 h⟩
    exact le_of_mul_le_mul_right (h2.trans h1) hpos
  have hN : (0 : ℝ) ≤ Fintype.card (SUnitEquation.Sub (Fin m) (k + 1)) := Nat.cast_nonneg _
  calc σ (k + 1) ^ 2 * sumSq C
      ≤ σ (k + 1) ^ 2 * (Fintype.card (SUnitEquation.Sub (Fin m) (k + 1)) * p s₁) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = Fintype.card (SUnitEquation.Sub (Fin m) (k + 1)) * p s₂ * σ k ^ 2 := by
        rw [hp₁, hp₂]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsecond hN) (sq_nonneg _)

end GarsideBaxter.Anosov
