/-
The edge coordinates of two glued standard triples of flags.
-/
import Canon.Lemmas.Links2.FlagTriangle.Coordinates
import Canon.Published2.FlagTriangle

/-!
# The edge coordinates of glued flag triangles

The third flag of a standard triple starts with a vector whose entries are equal up to signs.  So
the edge functions of two standard triples, glued by the crossing element, are quotients of diagonal
entries of that element.

## Main statement

* `Published2.FlagTriangle.edgeCoordinate_crossingElement`
-/

open HigherTeichmuller Matrix FockGoncharov
open scoped MatrixGroups

namespace Published2.FlagTriangle

variable {K : Type*} [Field K] {n : ℕ}

private theorem strips_mulVec_sum (X : ℕ → ℕ → ℕ → Kˣ) {r d : ℕ} (h : r + d = n) :
    (strips X r d : GL (Fin (n + 1)) K).1 *ᵥ (∑ k ∈ Finset.range (r + 1), unitVec K n k) =
      (∏ j ∈ Finset.Ico r n, stripWeight n (stripCoord X n j) j) •
        ∑ k ∈ Finset.range (n + 1), unitVec K n k := by
  induction d generalizing r with
  | zero =>
    obtain rfl : r = n := h
    simp [strips]
  | succ d ih =>
    have h1 : (strip (stripCoord X n r) r (n - 1 - r) : GL (Fin (n + 1)) K).1 *ᵥ
        (∑ k ∈ Finset.range (r + 1), unitVec K n k) =
        stripWeight n (stripCoord X n r) r • ∑ k ∈ Finset.range (r + 2), unitVec K n k := by
      rw [Finset.sum_range_succ _ (r + 1), Matrix.mulVec_sum, Finset.sum_range_succ, smul_add,
        Finset.smul_sum, Finset.sum_range_succ _ r, strip_mulVec _ (by omega), if_pos le_rfl,
        max_eq_right (by omega), add_assoc]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [strip_mulVec _ (by omega), if_neg (by omega), max_eq_right (by omega), add_zero]
    rw [strips_succ, Units.val_mul, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul,
      ih (by omega), smul_smul, Finset.prod_eq_prod_Ico_succ_bot (show r < n by omega)]

/-- The first column of the matrix of a snake is constant. -/
theorem exists_snakeTransition_mulVec (X : ℕ → ℕ → ℕ → Kˣ) :
    ∃ s : K, s ≠ 0 ∧
      (snakeTransition X : GL (Fin (n + 1)) K).1 *ᵥ unitVec K n 0 = fun _ => s := by
  refine ⟨∏ j ∈ Finset.Ico 0 n, stripWeight n (stripCoord X n j) j,
    Finset.prod_ne_zero_iff.2 fun _ _ => stripWeight_ne_zero _ _, ?_⟩
  have h := strips_mulVec_sum X (Nat.zero_add n)
  rw [Finset.sum_range_one] at h
  rw [snakeTransition_eq_strips, h]
  ext j
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  simp [unitVec, Finset.sum_ite_eq, j.2]

/-- In a determinant with all vectors of the standard basis but one, the other vector counts by its
coordinate. -/
theorem rowsDet_insert (l r : List (Fin (n + 1) → K)) (hlen : l.length + r.length + 1 ≤ n + 1)
    (v : Fin (n + 1) → K) (k : Fin (n + 1))
    (h : ∀ j ≤ n, j ≠ k → unitVec K n j ∈ Submodule.span K {x | x ∈ l ∨ x ∈ r}) :
    rowsDet (l ++ v :: r) = v k * rowsDet (l ++ unitVec K n k :: r) := by
  refine rowsDet_replace l r hlen ?_
  have hv : v = ∑ j : Fin (n + 1), v j • unitVec K n j := by
    ext i
    simp [Finset.sum_apply, unitVec, ← Fin.ext_iff]
  have h1 : v - v k • unitVec K n k = ∑ j ∈ Finset.univ.erase k, v j • unitVec K n j := by
    rw [sub_eq_iff_eq_add', Finset.add_sum_erase _ (fun j : Fin (n + 1) => v j • unitVec K n j)
      (Finset.mem_univ k)]
    exact hv
  rw [h1]
  exact sum_mem fun j hj => Submodule.smul_mem _ _ (h j (Nat.lt_succ_iff.1 j.2) fun h2 =>
    Finset.ne_of_mem_erase hj (Fin.ext h2))

theorem mk_smul_flag (g h : GL (Fin n) K) :
    ProjGenLinGroup.mk g • (h : Flag K n) = ((g * h : GL (Fin n) K) : Flag K n) :=
  (ProjGenLinGroup.mk_smul ..).trans (MulAction.Quotient.smul_mk _ _ _)

theorem edgeDiagonal_mulVec (x : Fin n → Kˣ) (v : Fin (n + 1) → K) (j : Fin (n + 1)) :
    ((edgeDiagonal x : GL (Fin (n + 1)) K).1 *ᵥ v) j =
      (∏ a ∈ Finset.univ.filter fun a : Fin n => j ≤ a.castSucc, (x a : K)) * v j := by
  have h : (edgeDiagonal x : GL (Fin (n + 1)) K).1 = Matrix.diagonal fun j : Fin (n + 1) =>
      ∏ a ∈ Finset.univ.filter fun a : Fin n => j ≤ a.castSucc, (x a : K) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [edgeDiagonal]
    · simp [edgeDiagonal, h]
  rw [h, Matrix.mulVec_diagonal]

theorem antidiagonalSign_mulVec_apply (v : Fin (n + 1) → K) (j : Fin (n + 1)) :
    ((antidiagonalSign : GL (Fin (n + 1)) K).1 *ᵥ v) j = (-1) ^ (j.rev : ℕ) * v j.rev := by
  have h : ∀ k : Fin (n + 1), (antidiagonalSign : GL (Fin (n + 1)) K).1 j k =
      if j.rev = k then (-1) ^ (k : ℕ) else 0 := fun k => by
    simp [antidiagonalSign, Matrix.mul_apply, Matrix.diagonal_apply]
  simp [Matrix.mulVec, dotProduct, h]

/-- The determinant of `p` vectors of the standard flag, `q` of the opposite one, and the vector
between them. -/
private def middleDet (K : Type*) [Field K] (n p q : ℕ) : K :=
  rowsDet (prefixCols (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p ++
    (prefixCols (antidiagonalSign : GL (Fin (n + 1)) K).1 q ++ [unitVec K n p]))

private theorem mem_span_prefixCols {p q : ℕ} (h : p + q = n) {j : ℕ} (hj : j ≤ n) (hp : j ≠ p) :
    unitVec K n j ∈ Submodule.span K
      {x | x ∈ prefixCols (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p ∨
        x ∈ prefixCols (antidiagonalSign : GL (Fin (n + 1)) K).1 q} := by
  rcases lt_or_gt_of_ne hp with h1 | h1
  · refine Submodule.subset_span (Or.inl ?_)
    have := colVec_mem_prefixCols (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) h1
    rwa [colVec_eq, Matrix.one_mulVec] at this
  · have h3 : unitVec K n j = (-1 : K) ^ (n - j) •
        colVec (antidiagonalSign : GL (Fin (n + 1)) K).1 (n - j) := by
      rw [colVec_eq, antidiagonalSign_mulVec (by omega), show n - (n - j) = j by omega,
        smul_smul, ← pow_add, Even.neg_one_pow ⟨n - j, rfl⟩, one_smul]
    rw [h3]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr (colVec_mem_prefixCols _ (by omega))))

private theorem rowsDet_last {p q : ℕ} (h : p + q = n) (w : Fin (n + 1) → K) (k : Fin (n + 1))
    (hk : (k : ℕ) = p) :
    rowsDet (prefixCols (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p ++
      (prefixCols (antidiagonalSign : GL (Fin (n + 1)) K).1 q ++ [w])) =
        w k * middleDet K n p q := by
  have h1 := rowsDet_insert (prefixCols (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p ++
    prefixCols (antidiagonalSign : GL (Fin (n + 1)) K).1 q) [] (by simp; omega) w k fun j hj hjk =>
      Submodule.span_mono (fun x hx => Or.inl (List.mem_append.2 hx))
        (mem_span_prefixCols h hj (hk ▸ hjk))
  rw [← List.append_assoc, h1, middleDet, hk, List.append_assoc]

private theorem rowsDet_middle {p q : ℕ} (h : p + q = n) (w : Fin (n + 1) → K) (k : Fin (n + 1))
    (hk : (k : ℕ) = p) :
    rowsDet (prefixCols (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p ++
      w :: prefixCols (antidiagonalSign : GL (Fin (n + 1)) K).1 q) =
        (-1) ^ q * (w k * middleDet K n p q) := by
  have h1 := rowsDet_move (prefixCols (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p)
    (prefixCols (antidiagonalSign : GL (Fin (n + 1)) K).1 q) [] w (by simp; omega)
  rw [List.append_nil, length_prefixCols, rowsDet_last h w k hk] at h1
  exact h1

private theorem middleDet_ne_zero {p q : ℕ} (h : p + q = n) : middleDet K n p q ≠ 0 := by
  intro h0
  have h1 := rowsDet_middle (K := K) h (unitVec K n p) ⟨p, by omega⟩ rfl
  rw [h0, mul_zero, mul_zero] at h1
  have h2 := oppositeMinor_ne_zero (K := K) (n := n) (a := p + 1) (by omega)
  refine mul_ne_zero (det_antidiagonalSign_ne_zero (K := K) (n := n)) h2 ?_
  rw [oppositeMinor, ← rowsDet_map_mulVec, List.map_append, ← prefixCols_mul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, prefixCols_succ, List.append_assoc, List.singleton_append,
    colVec_eq, Matrix.one_mulVec, show n + 1 - (p + 1) = q by omega, List.map_map, ← h1,
    prefixCols_eq _ q]
  rfl

/-- **Gluing.** When the standard triple with the vertex coordinates `X'` is glued to the one with
the vertex coordinates `X` by the crossing element, the edge functions of the four flags are the
given edge coordinates. -/
theorem edgeCoordinate_crossingElement (X X' : ℕ → ℕ → ℕ → Kˣ) (x : Fin n → Kˣ) (a : Fin n) :
    edgeCoordinate ![(standardFrames (n := n) X 0 : Flag K (n + 1)),
      crossingElement x • (standardFrames (n := n) X' 2 : Flag K (n + 1)),
      (standardFrames (n := n) X 1 : Flag K (n + 1)),
      (standardFrames (n := n) X 2 : Flag K (n + 1))] (a + 1) = x a := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (a : ℕ) + 1 + b = n := ⟨n - a - 1, by omega⟩
  set S : GL (Fin (n + 1)) K := antidiagonalSign
  set N : GL (Fin (n + 1)) K := snakeTransition fun a b c => X a c b
  set N' : GL (Fin (n + 1)) K := snakeTransition fun a b c => X' a c b
  set D : GL (Fin (n + 1)) K := edgeDiagonal x
  obtain ⟨s, hs, hN⟩ := exists_snakeTransition_mulVec (n := n) fun a b c => X a c b
  obtain ⟨s', hs', hN'⟩ := exists_snakeTransition_mulVec (n := n) fun a b c => X' a c b
  have hg : ![(standardFrames (n := n) X 0 : Flag K (n + 1)),
      crossingElement x • (standardFrames (n := n) X' 2 : Flag K (n + 1)),
      (standardFrames (n := n) X 1 : Flag K (n + 1)),
      (standardFrames (n := n) X 2 : Flag K (n + 1))] =
        fun i => (![1, D * S * (S * N'), S, S * N] i : Flag K (n + 1)) := by
    funext i
    fin_cases i
    exacts [rfl, mk_smul_flag _ _, rfl, rfl]
  have hu : ∀ j, colVec (S * N).1 0 j = (-1) ^ (j.rev : ℕ) * s := fun j => by
    rw [colVec_eq, Units.val_mul, ← Matrix.mulVec_mulVec, hN, antidiagonalSign_mulVec_apply]
  rw [hg, edgeCoordinate_mk, edgeXRatio, show n + 1 - ((a : ℕ) + 1) = b + 1 by omega,
    Nat.add_sub_cancel, Nat.add_sub_cancel, wedgeMinor_four _ _ (by simp; omega),
    wedgeMinor_four _ _ (by simp; omega), wedgeMinor_four _ _ (by simp; omega),
    wedgeMinor_four _ _ (by simp; omega)]
  have hone : ∀ g : Matrix (Fin (n + 1)) (Fin (n + 1)) K, prefixCols g 1 = [colVec g 0] :=
    fun _ => rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, prefixCols_zero, hone,
    List.nil_append, List.append_nil, List.singleton_append, Units.val_one]
  rw [rowsDet_last hb _ a.succ rfl, rowsDet_last (show (a : ℕ) + (b + 1) = n by omega) _ a.castSucc
    rfl, rowsDet_middle hb _ a.succ rfl, rowsDet_middle (show (a : ℕ) + (b + 1) = n by omega) _
    a.castSucc rfl]
  have hv : ∀ j, colVec (D * S * (S * N')).1 0 j =
      (∏ i ∈ Finset.univ.filter fun i : Fin n => j ≤ i.castSucc, (x i : K)) *
        ((-1) ^ (j.rev : ℕ) * ((-1) ^ (j : ℕ) * s')) := fun j => by
    rw [colVec_eq, mul_assoc, Units.val_mul, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN', edgeDiagonal_mulVec,
      antidiagonalSign_mulVec_apply, antidiagonalSign_mulVec_apply, Fin.rev_rev]
  have hx : ∏ i ∈ Finset.univ.filter fun i : Fin n => a.castSucc ≤ i.castSucc, (x i : K) =
      x a * ∏ i ∈ Finset.univ.filter fun i : Fin n => a.succ ≤ i.castSucc, (x i : K) := by
    have hset : (Finset.univ.filter fun i : Fin n => a.castSucc ≤ i.castSucc) =
        insert a (Finset.univ.filter fun i : Fin n => a.succ ≤ i.castSucc) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
        Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      omega
    rw [hset, Finset.prod_insert (by simp)]
  have hx0 : ∏ i ∈ Finset.univ.filter fun i : Fin n => a.succ ≤ i.castSucc, (x i : K) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => (x i).ne_zero
  have h1 := middleDet_ne_zero (K := K) hb
  have h2 := middleDet_ne_zero (K := K) (show (a : ℕ) + (b + 1) = n by omega)
  have hr : (a.castSucc.rev : ℕ) = (a.succ.rev : ℕ) + 1 := by
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  rw [hu, hu, hv, hv, hx, hr, Fin.val_castSucc, Fin.val_succ, div_eq_iff]
  · ring
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) hs) h2) (mul_ne_zero (by simp)
      (mul_ne_zero (mul_ne_zero hx0 (by simp [hs'])) h1))

end Published2.FlagTriangle
