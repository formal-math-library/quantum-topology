/-
The map between two intervals of a positive configuration of flags is totally positive.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Canon.Lemmas.GarsideBaxter.Anosov.CircleOrder
import Canon.Lemmas.GarsideBaxter.Anosov.Endpoints
import Canon.Lemmas.GarsideBaxter.Anosov.TotalPositivity
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Flags.Standard
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.PositiveMap

/-!
# Totally positive interval maps

For totally positive unitriangular `u₁, …, u₄, u`, a matrix that carries the standard flag, the
opposite flag and the flag of `u` to the flags of `u₁u₂u₃u₄`, `u₁u₂` and `u₁u₂u₃` is totally
positive up to a scalar: it is `u₁u₂` times a lower triangular matrix whose minors on the leading
columns are those of `u₃u₄` on the trailing ones.  So a positive representation carries the frames
of positively ordered triples of endpoints to one another by totally positive matrices.

## Main results

* `GarsideBaxter.Anosov.exists_smul_isTotallyPositive`: the matrix statement.
* `GarsideBaxter.Anosov.exists_frames`: the steps of a positive representation.
-/

open Matrix FockGoncharov GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups LinearAlgebra.Projectivization
open GarsideBaxter.IsTotallyPositiveUpperTriangular (minor_nonneg minor_pos)

namespace GarsideBaxter.Anosov

variable {m : ℕ}

/-! ### Indices and sums -/

/-- The last `n` indices, in their order. -/
def trailing {n : ℕ} (h : n ≤ m) (l : Fin n) : Fin m :=
  (Fin.castLE h l.rev).rev

/-- The values of the trailing indices. -/
theorem val_trailing {n : ℕ} (h : n ≤ m) (l : Fin n) : (trailing h l : ℕ) = m - n + l := by
  simp only [trailing, Fin.val_rev, Fin.val_castLE]
  omega

/-- The trailing indices increase. -/
theorem strictMono_trailing {n : ℕ} (h : n ≤ m) : StrictMono (trailing h) := fun a b hab => by
  rw [Fin.lt_def, val_trailing, val_trailing]
  omega

/-- The increasing choices of indices end before the trailing one. -/
theorem le_trailing {n : ℕ} (h : n ≤ m) {r : Fin n → Fin m} (hr : StrictMono r) (i : Fin n) :
    r i ≤ trailing h i := by
  have key : ∀ (d : ℕ) (i : Fin n), (i : ℕ) + d + 1 = n → (r i : ℕ) + d < m := by
    intro d
    induction d with
    | zero => intro i _; exact (r i).isLt
    | succ d ih =>
      intro i hi
      have h1 : (r i : ℕ) < r ⟨i + 1, by omega⟩ := hr (by simp [Fin.lt_def])
      have h2 := ih ⟨i + 1, by omega⟩ (by simp; omega)
      omega
  have := key (n - 1 - i) i (by omega)
  rw [Fin.le_def, val_trailing]
  omega

/-- A sum of values that vanish from `n` on is a sum over the first `n` indices. -/
theorem sum_eq_sum_castLE {n : ℕ} (h : n ≤ m) (f : Fin m → ℝ)
    (hf : ∀ j : Fin m, n ≤ (j : ℕ) → f j = 0) : ∑ j, f j = ∑ l : Fin n, f (Fin.castLE h l) := by
  refine ((Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j ?_).symm).trans
    (Finset.sum_map Finset.univ (Fin.castLEEmb h) f)
  by_contra hlt
  exact hj (Finset.mem_map.2 ⟨⟨j, by omega⟩, Finset.mem_univ _, rfl⟩)

/-- A lower triangular matrix on the first indices with ones on the diagonal has determinant
one. -/
theorem det_castLE_eq_one {N : Matrix (Fin m) (Fin m) ℝ} (hN : ∀ i j, i < j → N i j = 0)
    (hN1 : ∀ i, N i i = 1) {n : ℕ} (h : n ≤ m) :
    (N.submatrix (Fin.castLE h) (Fin.castLE h)).det = 1 := by
  rw [det_of_isLowerTriangular _ fun i j hij => ?_]
  · exact Finset.prod_eq_one fun i _ => hN1 _
  · exact hN _ _ hij

/-! ### Flags -/

/-- An element that carries the opposite flag to that of `h` differs from `h` by a lower
triangular matrix. -/
theorem lower_of_smul_minusFlag_eq {g h : GL (Fin m) ℝ}
    (e : g • minusFlag m = h • minusFlag m) :
    ∀ i j : Fin m, i < j → ((h⁻¹ * g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i j = 0 :=
  fun _ _ hij => (smul_minusFlag_eq_self_iff _).1 (by rw [mul_smul, e, inv_smul_smul]) hij

/-- An element that carries the standard flag to the opposite flag of `h`: an upper triangular
matrix takes its columns to those of `h` in the reverse order. -/
theorem exists_upper_of_smul_plusFlag_eq {g h : GL (Fin m) ℝ}
    (e : g • plusFlag m = h • minusFlag m) :
    ∃ U : Matrix (Fin m) (Fin m) ℝ, (∀ i j, j < i → U i j = 0) ∧
      (g : Matrix (Fin m) (Fin m) ℝ) * U =
        (h : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.rev := by
  unfold plusFlag minusFlag at e
  rw [MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul,
    smul_eq_mul, mul_one] at e
  refine ⟨_, fun i j hij => e hij, ?_⟩
  rw [Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.one_mul]
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev (fun k _ hk => by
    simp [Fin.rev_eq_iff, hk]) (by simp)]
  simp [Matrix.one_apply]

/-! ### A lower triangular matrix with the columns of a totally positive one -/

variable {N P U : Matrix (Fin m) (Fin m) ℝ}

/-- The leading minors of `N` are the trailing ones of `P` up to a common factor. -/
theorem minor_prefix (hN : ∀ i j, i < j → N i j = 0) (hN1 : ∀ i, N i i = 1)
    (hU : ∀ i j, j < i → U i j = 0) (hNU : N * U = P.submatrix id Fin.rev) {n : ℕ} (h : n ≤ m)
    (I : Fin n → Fin m) :
    (N.submatrix I (Fin.castLE h)).det * (P.submatrix (Fin.castLE h) (trailing h)).det =
      (P.submatrix I (trailing h)).det := by
  set T := U.submatrix (Fin.castLE h) fun l : Fin n => Fin.castLE h l.rev
  have key : ∀ J : Fin n → Fin m,
      P.submatrix J (trailing h) = N.submatrix J (Fin.castLE h) * T := by
    intro J
    ext i j
    have h1 : P (J i) (trailing h j) = (N * U) (J i) (Fin.castLE h j.rev) := by
      rw [hNU]
      rfl
    rw [submatrix_apply, h1, Matrix.mul_apply, sum_eq_sum_castLE h]
    · rfl
    intro l hl
    refine mul_eq_zero_of_right _ (hU _ _ ?_)
    simp only [Fin.lt_def, Fin.val_castLE, Fin.val_rev]
    omega
  rw [key, key, det_mul, det_mul, det_castLE_eq_one hN hN1 h, one_mul]

variable (hP : P.IsTotallyPositiveUpperTriangular) (hN : ∀ i j, i < j → N i j = 0)
  (hN1 : ∀ i, N i i = 1) (hU : ∀ i j, j < i → U i j = 0)
  (hNU : N * U = P.submatrix id Fin.rev)
include hP hN hN1 hU hNU

/-- The minors of `N` on consecutive columns are positive if their rows lie low enough. -/
theorem minor_window_pos {k a : ℕ} (ha : a + k ≤ m) {r c : Fin k → Fin m} (hr : StrictMono r)
    (hc : ∀ i, (c i : ℕ) = a + i) (hra : ∀ i, a ≤ (r i : ℕ)) :
    0 < (N.submatrix r c).det := by
  set R := Fin.append (Fin.castLE (n := a) (m := m) (by omega)) r
  have hR : StrictMono R := by
    intro x y hxy
    induction x using Fin.addCases <;> induction y using Fin.addCases <;>
      simp only [R, Fin.append_left, Fin.append_right]
    · exact hxy
    · rename_i i j
      exact Fin.lt_def.2 (lt_of_lt_of_le i.isLt (hra j))
    · rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy
      omega
    · refine hr ?_
      rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hxy
      exact Fin.lt_def.2 (by omega)
  have h1 := minor_prefix hN hN1 hU hNU ha R
  have h2 : (N.submatrix R (Fin.castLE ha)).det = (N.submatrix r c).det := by
    rw [← det_submatrix_equiv_self finSumFinEquiv, submatrix_submatrix,
      show N.submatrix (R ∘ finSumFinEquiv) (Fin.castLE ha ∘ finSumFinEquiv) =
        fromBlocks (N.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))) 0
          (N.submatrix r (Fin.castLE (by omega : a ≤ m))) (N.submatrix r c) from ?_,
      det_fromBlocks_zero₁₂, det_castLE_eq_one hN hN1, one_mul]
    have hcc : ∀ i, Fin.castLE ha (Fin.natAdd a i) = c i := fun i => Fin.ext (by simp [hc])
    ext (i | i) (j | j) <;> simp only [R, hcc, submatrix_apply, Function.comp_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply]
    · rfl
    · exact hN _ _ (by simp [Fin.lt_def, hc]; omega)
    · rfl
  rw [h2] at h1
  refine pos_of_mul_pos_left ?_ (minor_nonneg hP (Fin.strictMono_castLE ha)
    (strictMono_trailing ha))
  rw [h1]
  exact minor_pos hP hR (strictMono_trailing ha) (le_trailing ha hR)

/-- All minors of `N` on consecutive columns are non-negative. -/
theorem minor_consecutive_nonneg {k a : ℕ} (ha : a + k ≤ m) {r c : Fin k → Fin m}
    (hr : StrictMono r) (hc : ∀ i, (c i : ℕ) = a + i) : 0 ≤ (N.submatrix r c).det := by
  by_cases h : ∀ i, a ≤ (r i : ℕ)
  · exact (minor_window_pos hP hN hN1 hU hNU ha hr hc h).le
  · obtain ⟨i, hi⟩ := not_forall.1 h
    refine (det_eq_zero_of_row_eq_zero i fun j => hN _ _ ?_).ge
    rw [Fin.lt_def, hc]
    omega

/-- A totally positive unitriangular matrix times `N` is totally positive. -/
theorem isTotallyPositive_mul {V : Matrix (Fin m) (Fin m) ℝ}
    (hV : V.IsTotallyPositiveUpperTriangular) : (V * N).IsTotallyPositive := by
  refine isTotallyPositive_of_consecutive fun k r c a hr hc => ?_
  rcases k with _ | k
  · simp
  have ha : a + (k + 1) ≤ m := by
    have h1 := (c (Fin.last k)).isLt
    rw [hc, Fin.val_last] at h1
    omega
  have hk : k + 1 ≤ m := by omega
  rw [det_submatrix_mul_eq_sum_orderEmbedding]
  refine Finset.sum_pos' (fun s _ => mul_nonneg (minor_nonneg hV hr s.strictMono)
    (minor_consecutive_nonneg hP hN hN1 hU hNU ha s.strictMono hc))
    ⟨OrderEmbedding.ofStrictMono _ (strictMono_trailing hk), Finset.mem_univ _, mul_pos
      (minor_pos hV hr (strictMono_trailing hk) (le_trailing hk hr))
      (minor_window_pos hP hN hN1 hU hNU ha (strictMono_trailing hk) hc fun i => ?_)⟩
  rw [OrderEmbedding.coe_ofStrictMono, val_trailing]
  omega

omit hP in
/-- The coordinates in the columns of `N` of the last column of the first factor of `P` are
positive. -/
theorem coord_pos {A B : Matrix (Fin m) (Fin m) ℝ} (hAB : A * B = P)
    (hA : A.IsTotallyPositiveUpperTriangular) (hB : B.IsTotallyPositiveUpperTriangular)
    {e : Fin m} (he : ∀ j, j ≤ e) {x : Fin m → ℝ} (hx : N *ᵥ x = fun i => A i e) (i : Fin m) :
    0 < x i := by
  obtain ⟨n, hn⟩ := i
  have h1 : n + 1 ≤ m := hn
  have h0 : n ≤ m := hn.le
  have hP : P.IsTotallyPositiveUpperTriangular := hAB ▸
    IsTotallyPositiveUpperTriangular.mul hA hB
  set ι := Fin.castLE h1
  set z : Fin (n + 1) → ℝ := fun a => A (ι a) e
  set G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun a => Fin.snoc (fun l => P (ι a) (trailing h0 l)) (z a)
  set C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (N.submatrix ι ι).updateCol (Fin.last n) z
  have hC : C.det = x ⟨n, hn⟩ := by
    have hz : N.submatrix ι ι *ᵥ (x ∘ ι) = z := by
      funext a
      have := congrFun hx (ι a)
      simp only [Matrix.mulVec, dotProduct] at this ⊢
      rw [sum_eq_sum_castLE h1] at this
      · exact this
      · intro j hj
        exact mul_eq_zero_of_left (hN _ _ (by
          rw [Fin.lt_def, Fin.val_castLE]
          omega)) _
    have h3 : C = N.submatrix ι ι * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).updateCol
        (Fin.last n) (x ∘ ι) := by
      rw [mul_updateCol, Matrix.mul_one, hz]
    rw [h3, det_mul, det_castLE_eq_one hN hN1, one_mul, det_of_isUpperTriangular]
    · rw [Fin.prod_univ_castSucc, Finset.prod_eq_one fun l _ => ?_, one_mul]
      · simp only [updateCol_self, Function.comp_apply]
        rfl
      · simp
    · intro a b hab
      rw [updateCol_ne]
      · exact one_apply_ne hab.ne'
      · exact (lt_of_lt_of_le hab (Fin.le_last a)).ne
  have hCG : C.det * (P.submatrix (Fin.castLE h0) (trailing h0)).det = G.det := by
    rw [det_succ_column C (Fin.last n), det_succ_column G (Fin.last n), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e1 : (C.submatrix a.succAbove (Fin.last n).succAbove) =
        N.submatrix (ι ∘ a.succAbove) (Fin.castLE h0) := by
      ext p q
      simp only [submatrix_apply, Fin.succAbove_last, C,
        updateCol_ne (Fin.castSucc_lt_last q).ne]
      rfl
    have e2 : (G.submatrix a.succAbove (Fin.last n).succAbove) =
        P.submatrix (ι ∘ a.succAbove) (trailing h0) := by
      ext p q
      simp [G, Fin.succAbove_last]
    rw [e1, e2, ← minor_prefix hN hN1 hU hNU h0 (ι ∘ a.succAbove)]
    simp [C, G, updateCol_self]
    ring
  set Q : Matrix (Fin m) (Fin (n + 1)) ℝ :=
    Matrix.of fun a => Fin.snoc (fun l => B a (trailing h0 l)) (if a = e then 1 else 0)
  have hG : G = (A * Q).submatrix ι id := by
    ext a b
    induction b using Fin.lastCases with
    | last => simp [G, Q, z, Matrix.mul_apply]
    | cast b => simp [G, Q, ← hAB, Matrix.mul_apply]
  have hQ : ∀ s : Fin (n + 1) → Fin m, StrictMono s → (Q.submatrix s id).det =
      if s (Fin.last n) = e then (B.submatrix (s ∘ Fin.castSucc) (trailing h0)).det else 0 := by
    intro s hs
    rw [det_succ_column _ (Fin.last n), Finset.sum_eq_single (Fin.last n) (fun a _ ha => ?_)
      (by simp)]
    · split_ifs with h
      · have e3 : (Q.submatrix s id).submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
            B.submatrix (s ∘ Fin.castSucc) (trailing h0) := by
          ext p q
          simp [Q, Fin.succAbove_last]
        rw [e3]
        simp [Q, h, ← two_mul, pow_mul]
      · simp [Q, h]
    · have : s a ≠ e := fun h =>
        (hs (Fin.lt_last_iff_ne_last.2 ha)).not_ge (h ▸ he _)
      simp [Q, this]
  have hdet : 0 < G.det := by
    rw [hG, det_submatrix_mul_eq_sum_orderEmbedding]
    refine Finset.sum_pos' (fun s _ => mul_nonneg
      (minor_nonneg hA (Fin.strictMono_castLE h1) s.strictMono) ?_)
      ⟨OrderEmbedding.ofStrictMono _ (strictMono_trailing h1), Finset.mem_univ _, mul_pos
        (minor_pos hA (Fin.strictMono_castLE h1) (strictMono_trailing h1)
          (le_trailing h1 (Fin.strictMono_castLE h1))) ?_⟩
    · rw [hQ s s.strictMono]
      split_ifs
      · exact minor_nonneg hB (s.strictMono.comp Fin.strictMono_castSucc) (strictMono_trailing h0)
      · exact le_rfl
    · rw [hQ _ (OrderEmbedding.ofStrictMono _ (strictMono_trailing h1)).strictMono, if_pos]
      · have hs := (strictMono_trailing h1).comp (Fin.strictMono_castSucc (n := n))
        exact minor_pos hB hs (strictMono_trailing h0) (le_trailing h0 hs)
      · refine le_antisymm (he _) ?_
        simp only [OrderEmbedding.coe_ofStrictMono, Fin.le_def, val_trailing, Fin.val_last]
        omega
  rw [← hC]
  refine pos_of_mul_pos_left ?_ (minor_nonneg hP (Fin.strictMono_castLE h0)
    (strictMono_trailing h0))
  rw [hCG]
  exact hdet

omit hP hN hN1 hU hNU

/-- **One step is totally positive.** -/
theorem exists_smul_isTotallyPositive {u₁ u₂ u₃ u₄ u B : GL (Fin m) ℝ}
    (h₁ : IsTotallyPositiveUnipotent u₁) (h₂ : IsTotallyPositiveUnipotent u₂)
    (h₃ : IsTotallyPositiveUnipotent u₃) (h₄ : IsTotallyPositiveUnipotent u₄)
    (hu : IsTotallyPositiveUnipotent u)
    (hplus : B • plusFlag m = (u₁ * u₂ * u₃ * u₄) • minusFlag m)
    (hminus : B • minusFlag m = (u₁ * u₂) • minusFlag m)
    (hinner : B • u • minusFlag m = (u₁ * u₂ * u₃) • minusFlag m) :
    ∃ s : ℝ, s ≠ 0 ∧ (s • (B : Matrix (Fin m) (Fin m) ℝ)).IsTotallyPositive := by
  rcases m with _ | m
  · refine ⟨1, one_ne_zero, fun k r c hr _ => ?_⟩
    rcases k with _ | k
    · simp
    · exact (r 0).elim0
  set M : GL (Fin (m + 1)) ℝ := (u₁ * u₂)⁻¹ * B with hM
  have hMlow : ∀ i j, i < j → (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j = 0 :=
    lower_of_smul_minusFlag_eq hminus
  have hdiag : ∀ i, (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i i ≠ 0 := by
    intro i hi
    refine M.det_ne_zero ?_
    rw [det_of_isLowerTriangular _ fun a b hab => hMlow a b hab]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  set D := fun i => (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i i
  set N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j =>
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j / D j
  have hMND : (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = N * diagonal D := by
    ext i j
    rw [mul_diagonal]
    exact (div_mul_cancel₀ _ (hdiag j)).symm
  have hN : ∀ i j, i < j → N i j = 0 := fun i j h => by simp [N, hMlow i j h]
  have hN1 : ∀ i, N i i = 1 := fun i => div_self (hdiag i)
  obtain ⟨U, hU, hMU⟩ := exists_upper_of_smul_plusFlag_eq (g := M) (h := u₃ * u₄) (by
    rw [hM, mul_smul, hplus, mul_assoc _ u₃ u₄, mul_smul, inv_smul_smul])
  rw [hMND, Matrix.mul_assoc] at hMU
  have hUD : ∀ i j, j < i → (diagonal D * U) i j = 0 := fun i j h => by
    rw [diagonal_mul, hU i j h, mul_zero]
  set L : GL (Fin (m + 1)) ℝ := (u₁ * u₂ * u₃)⁻¹ * (B * u) with hL
  have hLlow := lower_of_smul_minusFlag_eq (g := B * u) (h := u₁ * u₂ * u₃)
    (by rw [mul_smul, hinner])
  have hMu : M * u = u₃ * L := by
    rw [hL, hM]
    group
  set e := Fin.last m
  set c := (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) e e with hc
  have hc0 : c ≠ 0 := by
    intro h
    refine L.det_ne_zero ?_
    rw [det_of_isLowerTriangular _ fun a b hab => hLlow a b hab]
    exact Finset.prod_eq_zero (Finset.mem_univ e) h
  have hw : ∀ i, 0 < (u : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i e :=
    fun i => IsTotallyPositiveUnipotent.apply_pos hu (Fin.le_last i)
  have hx : N *ᵥ (fun i => c⁻¹ * (D i * (u : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i e)) =
      fun i => (u₃ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i e := by
    funext i
    have h := congrArg (fun g : GL (Fin (m + 1)) ℝ =>
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i e) hMu
    simp only [Units.val_mul, Matrix.mul_apply] at h
    rw [Finset.sum_eq_single (f := fun j => (u₃ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j *
      (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j e) e (fun j _ hj => mul_eq_zero_of_right _
        (hLlow j e (lt_of_le_of_ne (Fin.le_last j) hj))) (by simp)] at h
    rw [eq_comm, ← mul_right_inj' hc0]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [mul_comm c, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hMND, mul_diagonal]
    field_simp
  have hpos := coord_pos hN hN1 hUD hMU (A := (u₃ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
    (B := (u₄ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) (Units.val_mul _ _).symm h₃.2 h₄.2
    Fin.le_last hx
  have hTP := isTotallyPositive_mul (IsTotallyPositiveUpperTriangular.mul h₃.2 h₄.2)
    hN hN1 hUD (by rw [hMU, Units.val_mul]) (IsTotallyPositiveUpperTriangular.mul h₁.2 h₂.2)
  refine ⟨c⁻¹, inv_ne_zero hc0, fun k r s hr hs => ?_⟩
  have hB : c⁻¹ • (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      (u₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * u₂ * N *
        diagonal (fun i => c⁻¹ * D i) := by
    rw [show B = u₁ * u₂ * M by rw [hM]; group, Units.val_mul, Units.val_mul, hMND,
      ← Matrix.mul_smul, ← Matrix.mul_smul, ← diagonal_smul, ← Matrix.mul_assoc]
    rfl
  rw [hB, show ((u₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * u₂ * N *
      diagonal (fun i => c⁻¹ * D i)).submatrix r s = Matrix.of fun a b =>
        (c⁻¹ * D (s b)) * ((u₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * u₂ * N).submatrix r s a b
      from by ext a b; simp only [submatrix_apply, mul_diagonal, of_apply]; ring, det_mul_row]
  refine mul_pos (Finset.prod_pos fun b _ => pos_of_mul_pos_left ?_ (hw (s b)).le) (hTP k r s hr hs)
  rw [mul_assoc]
  exact hpos (s b)

/-- Diagonal entries that relate the frames of a positive triple have one sign. -/
theorem exists_sign_of_frames {g g' v w : GL (Fin m) ℝ} {F : Fin 3 → RealFlag m}
    (hv : IsTotallyPositiveUnipotent v) (hw : IsTotallyPositiveUnipotent w)
    (h0 : g • F 0 = plusFlag m) (h1 : g • F 1 = minusFlag m) (h2 : g • F 2 = v • minusFlag m)
    (h0' : g' • F 0 = plusFlag m) (h1' : g' • F 1 = minusFlag m)
    (h2' : g' • F 2 = w • minusFlag m) :
    ∃ (σ : ℝ) (d : Fin m → ℝ), σ ≠ 0 ∧ (∀ i, 0 < σ * d i) ∧
      (g : Matrix (Fin m) (Fin m) ℝ) = diagonal d * (g' : Matrix (Fin m) (Fin m) ℝ) := by
  have move : ∀ i x y, g' • F i = x → g • F i = y → (g * g'⁻¹) • x = y := fun i x y hx hy => by
    rw [mul_smul, ← hx, inv_smul_smul, hy]
  have ht := isDiag_of_smul_eq_self (move 0 _ _ h0' h0) (move 1 _ _ h1' h1)
  set d := fun i => ((g * g'⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i i
  have htd : ((g * g'⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = diagonal d :=
    ht.diagonal_diag.symm
  have hg : (g : Matrix (Fin m) (Fin m) ℝ) = diagonal d * (g' : Matrix (Fin m) (Fin m) ℝ) := by
    rw [← htd, ← Units.val_mul, inv_mul_cancel_right]
  have hd := mul_pos_of_smul_eq ht hw hv (move 2 _ _ h2' h2)
  rcases m with _ | m
  · exact ⟨1, d, one_ne_zero, fun i => i.elim0, hg⟩
  · exact ⟨d 0, d, apply_self_ne_zero_of_isDiag ht 0, hd 0, hg⟩

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)} {ρ : Γ →* RealPGL m}

/-- **The steps of a positive limit map.**  Frames can be chosen for the triples of endpoints so
that whenever a lift moves one triple to the far side of another, in cyclic order, every lift of
the image is totally positive between their frames, up to a scalar; and the flag of a point past a
triple is totally positive in the frame of that triple. -/
theorem exists_frames_of_map {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}
    (heq : ∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρ γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ (M • x) = A • Ψ x)
    (hpos : ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n →
      (∀ i, x i ∈ geodesicEndpoints ρ₀) → IsInPositiveOrder x → IsPositiveTuple (Ψ ∘ x)) :
    ∃ g : (Fin 3 → ℙ ℝ (Fin 2 → ℝ)) → GL (Fin m) ℝ,
      (∀ (ε : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ ε →
      ∀ t t' : Fin 3 → ℙ ℝ (Fin 2 → ℝ), (∀ i, t i ∈ geodesicEndpoints ρ₀) →
      (∀ i, t' i ∈ geodesicEndpoints ρ₀) →
      IsInPositiveOrder ![t 0, t 1, t 2, M • t' 1, M • t' 2, M • t' 0] →
      ∀ A : GL (Fin m) ℝ, (A : RealPGL m) = ρ ε → ∃ s : ℝ, s ≠ 0 ∧
        (s • ((g t * A * (g t')⁻¹ : GL (Fin m) ℝ) :
          Matrix (Fin m) (Fin m) ℝ)).IsTotallyPositive) ∧
      ∀ (t : Fin 3 → ℙ ℝ (Fin 2 → ℝ)) (y : ℙ ℝ (Fin 2 → ℝ)),
        (∀ i, t i ∈ geodesicEndpoints ρ₀) → y ∈ geodesicEndpoints ρ₀ →
        IsInPositiveOrder ![t 0, t 1, t 2, y] →
        ∃ u : GL (Fin m) ℝ, IsTotallyPositiveUnipotent u ∧ g t • Ψ y = u • minusFlag m := by
  classical
  refine ⟨fun t => if h : IsPositiveTuple (Ψ ∘ t) then h.choose else 1, ?_, ?_⟩
  · intro ε M hM t t' ht ht' hord A hA
    have hmem : ∀ i, ![t 0, t 1, t 2, M • t' 1, M • t' 2, M • t' 0] i ∈ geodesicEndpoints ρ₀ := by
      simp [Fin.forall_fin_succ, ht, smul_mem_endpoints hM (ht' _)]
    obtain ⟨G, u, hu, hG⟩ := hpos 6 _ (by norm_num) hmem hord
    have hleft : IsPositiveTuple (Ψ ∘ t) := hpos 3 t le_rfl ht (by
      convert isInPositiveOrder_comp hord (f := ![0, 1, 2])
        (Fin.strictMono_iff_lt_succ.2 (by decide)) using 1
      funext i
      fin_cases i <;> rfl)
    have hrot : IsInPositiveOrder fun i => M • t' i := by
      convert isInPositiveOrder_cons_last (isInPositiveOrder_comp hord (f := ![3, 4, 5])
        (Fin.strictMono_iff_lt_succ.2 (by decide))) using 1
      funext i
      fin_cases i <;> rfl
    have hright : IsPositiveTuple (Ψ ∘ t') := hpos 3 t' le_rfl ht' (by
      simpa using IsInPositiveOrder.smul hrot M⁻¹)
    obtain ⟨v, hv, hg⟩ := hleft.choose_spec
    obtain ⟨v', hv', hg'⟩ := hright.choose_spec
    simp only [dif_pos hleft, dif_pos hright]
    generalize hleft.choose = g at hg ⊢
    generalize hright.choose = g' at hg' ⊢
    have hA' : ∀ i, Ψ (M • t' i) = A • Ψ (t' i) := fun i => heq ε M A hM hA _ (ht' i)
    have q : ∀ i x, g' • Ψ (t' i) = x → (G * A * g'⁻¹) • x = G • Ψ (M • t' i) := fun i x hx => by
      rw [mul_smul, mul_smul, ← hx, inv_smul_smul, hA']
    have G5 := hG 5
    have G3 := hG 3
    have G4 := hG 4
    have p0 := hg' 0
    have p1 := hg' 1
    have p2 := hg' 2
    simp [List.range_succ] at G5 G3 G4 p0 p1 p2
    obtain ⟨s, hs0, hs⟩ := exists_smul_isTotallyPositive (B := G * A * g'⁻¹) (hu 0) (hu 1) (hu 2)
      (hu 3)
      (hv' 0)
      (by rw [q 0 _ p0, G5, mul_assoc, mul_assoc])
      (by rw [q 1 _ p1, G3])
      (by rw [q 2 _ p2, G4, mul_assoc])
    have f0 := hg 0
    have f1 := hg 1
    have f2 := hg 2
    have G0 := hG 0
    have G1 := hG 1
    have G2 := hG 2
    simp [List.range_succ] at f0 f1 f2 G0 G1 G2
    obtain ⟨σ, d, hσ0, hσ, hd⟩ := exists_sign_of_frames (F := Ψ ∘ t) (g := g) (g' := G) (hv 0)
      (hu 0)
      f0 f1 f2 G0 G1 G2
    refine ⟨σ * s, mul_ne_zero hσ0 hs0, fun k r c hr hc => ?_⟩
    have hmat : (σ * s) • ((g * A * g'⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) =
        diagonal (fun i => σ * d i) * (s • ((G * A * g'⁻¹ : GL (Fin m) ℝ) :
          Matrix (Fin m) (Fin m) ℝ)) := by
      simp only [Units.val_mul, hd, Matrix.mul_smul, Matrix.mul_assoc]
      rw [mul_comm σ, mul_smul, ← Matrix.smul_mul, ← diagonal_smul]
      rfl
    rw [hmat]
    rw [show (diagonal (fun i => σ * d i) * (s • ((G * A * g'⁻¹ : GL (Fin m) ℝ) :
        Matrix (Fin m) (Fin m) ℝ))).submatrix r c = Matrix.of fun a b => (σ * d (r a)) *
          (s • ((G * A * g'⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)).submatrix r c a b from by
      ext a b; rw [submatrix_apply, diagonal_mul]; rfl, det_mul_column]
    exact mul_pos (Finset.prod_pos fun a _ => hσ (r a)) (hs k r c hr hc)
  · intro t y ht hy hord
    have h4 : ∀ i, ![t 0, t 1, t 2, y] i ∈ geodesicEndpoints ρ₀ := by
      simp [Fin.forall_fin_succ, ht, hy]
    obtain ⟨G, u, hu, hG⟩ := hpos 4 _ (by norm_num) h4 hord
    have hleft : IsPositiveTuple (Ψ ∘ t) := hpos 3 t le_rfl ht (by
      convert isInPositiveOrder_comp hord (f := ![0, 1, 2])
        (Fin.strictMono_iff_lt_succ.2 (by decide)) using 1
      funext i
      fin_cases i <;> rfl)
    obtain ⟨v, hv, hg⟩ := hleft.choose_spec
    simp only [dif_pos hleft]
    generalize hleft.choose = g at hg ⊢
    have f0 := hg 0
    have f1 := hg 1
    have f2 := hg 2
    have G0 := hG 0
    have G1 := hG 1
    have G2 := hG 2
    have G3 := hG 3
    simp [List.range_succ] at f0 f1 f2 G0 G1 G2 G3
    have move : ∀ F x z : RealFlag m, G • F = x → g • F = z → (g * G⁻¹) • x = z :=
      fun F x z hx hz => by
      rw [mul_smul, ← hx, inv_smul_smul, hz]
    have htd := isDiag_of_smul_eq_self (move _ _ _ G0 f0) (move _ _ _ G1 f1)
    have hsign := mul_pos_of_smul_eq htd (hu 0) (hv 0) (move _ _ _ G2 f2)
    refine ⟨g * G⁻¹ * (u 0 * u 1) * (g * G⁻¹)⁻¹,
      isTotallyPositiveUnipotent_conj htd hsign
        (IsTotallyPositiveUnipotent.mul (hu 0) (hu 1)), ?_⟩
    rw [← smul_smul_minusFlag_of_isDiag htd]
    exact (move _ _ _ G3 rfl).symm

/-- **The steps of a positive representation.**  Frames can be chosen for the triples of
endpoints so that every step between them is totally positive up to a scalar. -/
theorem exists_frames (hρ : IsPositiveRep ρ₀ ρ) :
    ∃ g : (Fin 3 → ℙ ℝ (Fin 2 → ℝ)) → GL (Fin m) ℝ,
      ∀ (ε : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ ε →
      ∀ t t' : Fin 3 → ℙ ℝ (Fin 2 → ℝ), (∀ i, t i ∈ geodesicEndpoints ρ₀) →
      (∀ i, t' i ∈ geodesicEndpoints ρ₀) →
      IsInPositiveOrder ![t 0, t 1, t 2, M • t' 1, M • t' 2, M • t' 0] →
      ∀ A : GL (Fin m) ℝ, (A : RealPGL m) = ρ ε → ∃ s : ℝ, s ≠ 0 ∧
        (s • ((g t * A * (g t')⁻¹ : GL (Fin m) ℝ) :
          Matrix (Fin m) (Fin m) ℝ)).IsTotallyPositive := by
  obtain ⟨Ψ, heq, hpos⟩ := isPositiveRep_iff.1 hρ
  obtain ⟨g, hg, -⟩ := exists_frames_of_map heq hpos
  exact ⟨g, hg⟩

end GarsideBaxter.Anosov
