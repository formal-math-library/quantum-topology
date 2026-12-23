/-
The elementary matrices of a snake and their products, on the vectors of the standard basis.
-/
import Canon.Lemmas.Links2.AffineFlags.Minors
import Canon.Skein.Teichmuller.Higher.Snake

/-!
# The matrix of a snake on the standard basis

The matrix of a snake is a product of strips, one for each row of triangles, and each strip is a
product of elementary matrices.  A strip sends each vector of the standard basis to a combination of
this vector and the next one, so that the product of the strips is lower triangular.

## Main statements

* `Published2.FlagTriangle.strip_mulVec`: the columns of one strip.
* `Published2.FlagTriangle.strips_mulVec_sub_mem`: the columns of a product of strips, up to later
  vectors.
-/

open HigherTeichmuller Matrix FockGoncharov
open scoped MatrixGroups

namespace Published2.FlagTriangle

variable {K : Type*} [Field K] {n : ℕ}

/-- The vector `k` of the standard basis, zero beyond the last one. -/
def unitVec (K : Type*) [Field K] (n k : ℕ) : Fin (n + 1) → K :=
  fun j => if (j : ℕ) = k then 1 else 0

theorem unitVec_eq_zero {k : ℕ} (h : n < k) : unitVec K n k = 0 := by
  ext j
  exact if_neg (by omega)

theorem colVec_eq (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (k : ℕ) :
    colVec A k = A *ᵥ unitVec K n k := by
  unfold colVec
  split_ifs with h
  · ext j
    simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct, unitVec, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single (⟨k, h⟩ : Fin (n + 1))] <;> simp +contextual [Fin.ext_iff]
  · rw [unitVec_eq_zero (by omega), Matrix.mulVec_zero]

theorem coe_rootEmbedding (i : Fin n) (t : K) :
    ((rootEmbedding i (SpecialLinearGroup.lowerUnipotent t) : GL (Fin (n + 1)) K) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) K) = Matrix.transvection i.succ i.castSucc t := by
  have h : ((SpecialLinearGroup.lowerUnipotent t : SpecialLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) - 1 = Matrix.single 1 0 t := by
    change Matrix.transvection 1 0 t - 1 = _
    simp [transvection]
  simp only [rootEmbedding, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk, h,
    transvection]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Matrix.transpose_apply]
  by_cases ha : a = i.succ <;> by_cases hb : b = i.castSucc <;> simp [ha, hb, Ne.symm, eq_comm]

theorem coe_corootHom (i : Fin n) (t : Kˣ) :
    ((corootHom i t : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
      Matrix.diagonal fun j : Fin (n + 1) => if (j : ℕ) ≤ i then (t : K) else 1 := by
  ext a b
  by_cases h : a = b
  · subst h
    simp only [corootHom]
    by_cases h : (a : ℕ) ≤ i <;> simp [h]
  · simp [corootHom, h]

/-- The elementary matrix `F i`, the identity for `i` out of range. -/
def lowerStep (K : Type*) [Field K] (n i : ℕ) : GL (Fin (n + 1)) K :=
  if h : i < n then rootEmbedding ⟨i, h⟩ (SpecialLinearGroup.lowerUnipotent 1) else 1

/-- The diagonal matrix `H i t`, the identity for `i` out of range. -/
def diagStep (n i : ℕ) (t : Kˣ) : GL (Fin (n + 1)) K :=
  if h : i < n then corootHom ⟨i, h⟩ t else 1

theorem lowerStep_mulVec (i k : ℕ) :
    (lowerStep K n i : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ unitVec K n k =
      unitVec K n k + if k = i then unitVec K n (k + 1) else 0 := by
  unfold lowerStep
  split_ifs with h hk hk
  · subst hk
    rw [coe_rootEmbedding, transvection, Matrix.add_mulVec, Matrix.one_mulVec, single_mulVec_eq]
    congr 1
    ext j
    simp [unitVec, Pi.single_apply, Fin.ext_iff]
  · rw [coe_rootEmbedding, transvection, Matrix.add_mulVec, Matrix.one_mulVec, single_mulVec_eq]
    simp [unitVec, Ne.symm hk]
  · subst hk
    simp [unitVec_eq_zero (show n < k + 1 by omega)]
  · simp

theorem diagStep_mulVec {i : ℕ} (hi : i < n) (t : Kˣ) (k : ℕ) :
    (diagStep n i t : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ unitVec K n k =
      (if k ≤ i then (t : K) else 1) • unitVec K n k := by
  rw [diagStep, dif_pos hi, coe_corootHom]
  ext j
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, unitVec]
  split_ifs with h1 h2 h2 <;> simp_all

/-! ### One strip -/

/-- The product of the elementary matrices of one strip of triangles from the index `s` on. -/
def strip (Y : ℕ → Kˣ) (s d : ℕ) : GL (Fin (n + 1)) K :=
  ((List.range' s d).map fun i => diagStep n (i + 1) (Y i) * lowerStep K n i).prod *
    lowerStep K n (n - 1)

/-- The product of the coordinates of one strip from the index `k` on. -/
def stripWeight (n : ℕ) (Y : ℕ → Kˣ) (k : ℕ) : K :=
  ∏ i ∈ Finset.Ico k (n - 1), (Y i : K)

theorem stripWeight_ne_zero (Y : ℕ → Kˣ) (k : ℕ) : stripWeight n Y k ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => (Y i).ne_zero

theorem stripWeight_eq_one (Y : ℕ → Kˣ) {k : ℕ} (h : n - 1 ≤ k) : stripWeight n Y k = 1 := by
  simp [stripWeight, Finset.Ico_eq_empty_of_le h]

theorem stripWeight_eq_mul (Y : ℕ → Kˣ) {k : ℕ} (h : k < n - 1) :
    stripWeight n Y k = Y k * stripWeight n Y (k + 1) :=
  Finset.prod_eq_prod_Ico_succ_bot h _

theorem strip_mulVec (Y : ℕ → Kˣ) {s d : ℕ} (h : s + d + 1 = n) (k : ℕ) :
    (strip Y s d : GL (Fin (n + 1)) K).1 *ᵥ unitVec K n k =
      stripWeight n Y (max (k - 1) s) • unitVec K n k +
        if s ≤ k then stripWeight n Y k • unitVec K n (k + 1) else 0 := by
  induction d generalizing s with
  | zero =>
    have hs : n - 1 = s := by omega
    rw [stripWeight_eq_one Y (hs.le.trans (le_max_right _ _)), one_smul]
    simp only [strip, List.range'_zero, List.map_nil, List.prod_nil, one_mul]
    rw [lowerStep_mulVec, hs]
    rcases lt_trichotomy k s with hk | hk | hk
    · rw [if_neg hk.ne, if_neg (by omega)]
    · rw [if_pos hk, if_pos (by omega), stripWeight_eq_one Y (by omega), one_smul]
    · rw [if_neg (by omega), if_pos (by omega), unitVec_eq_zero (show n < k + 1 by omega),
        smul_zero]
  | succ d ih =>
    have hs : (strip Y s (d + 1) : GL (Fin (n + 1)) K) =
        diagStep n (s + 1) (Y s) * (lowerStep K n s * strip Y (s + 1) d) := by
      simp [strip, List.range'_succ, mul_assoc]
    have hw := stripWeight_eq_mul Y (show s < n - 1 by omega)
    rw [hs, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ih (by omega)]
    rcases lt_trichotomy k s with hk | hk | hk
    · rw [if_neg (by omega), if_neg (by omega), max_eq_right (by omega), max_eq_right (by omega),
        add_zero, add_zero, Matrix.mulVec_smul, Matrix.mulVec_smul, lowerStep_mulVec,
        if_neg hk.ne, add_zero, diagStep_mulVec (by omega), if_pos (by omega), smul_smul, hw,
        mul_comm]
    · subst hk
      rw [if_neg (by omega), if_pos le_rfl, max_eq_right (by omega), max_eq_right (by omega),
        add_zero, Matrix.mulVec_smul, Matrix.mulVec_smul, lowerStep_mulVec, if_pos rfl,
        Matrix.mulVec_add, diagStep_mulVec (by omega), diagStep_mulVec (by omega),
        if_pos (by omega), if_pos le_rfl, smul_add, smul_smul, smul_smul, hw, mul_comm]
    · rw [if_pos (by omega), if_pos (by omega), Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
        lowerStep_mulVec, lowerStep_mulVec, if_neg (by omega), if_neg (by omega), add_zero,
        add_zero, diagStep_mulVec (by omega), diagStep_mulVec (by omega), smul_smul,
        if_neg (show ¬ k + 1 ≤ s + 1 by omega), one_smul,
        max_eq_left (show s ≤ k - 1 by omega)]
      congr 2
      split_ifs with h1
      · obtain rfl : k = s + 1 := by omega
        rw [max_eq_right (by omega), Nat.add_sub_cancel, mul_comm, ← hw]
      · rw [max_eq_left (by omega), mul_one]

/-! ### All strips -/

/-- The coordinates of the strip `j`. -/
def stripCoord (X : ℕ → ℕ → ℕ → Kˣ) (n j : ℕ) : ℕ → Kˣ :=
  fun i => X (n - 2 - i) (i - j) j

/-- The product of the strips with the `d` indices from `r` on, the last one first. -/
def strips (X : ℕ → ℕ → ℕ → Kˣ) (r d : ℕ) : GL (Fin (n + 1)) K :=
  ((List.range' r d).reverse.map fun j => strip (stripCoord X n j) j (n - 1 - j)).prod

theorem snakeTransition_eq_strips (X : ℕ → ℕ → ℕ → Kˣ) :
    (snakeTransition X : GL (Fin (n + 1)) K) = strips X 0 n := by
  rw [strips, ← List.range_eq_range']
  rfl

theorem strips_succ (X : ℕ → ℕ → ℕ → Kˣ) (r d : ℕ) :
    (strips X r (d + 1) : GL (Fin (n + 1)) K) =
      strips X (r + 1) d * strip (stripCoord X n r) r (n - 1 - r) := by
  simp [strips, List.range'_succ]

/-- The diagonal entry `k` of the product of the strips from `r` on. -/
def stripsWeight (X : ℕ → ℕ → ℕ → Kˣ) (n r k : ℕ) : K :=
  ∏ j ∈ Finset.Ico r n, stripWeight n (stripCoord X n j) (max (k - 1) j)

theorem stripsWeight_ne_zero (X : ℕ → ℕ → ℕ → Kˣ) (r k : ℕ) : stripsWeight X n r k ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => stripWeight_ne_zero _ _

theorem stripsWeight_eq_mul (X : ℕ → ℕ → ℕ → Kˣ) {r : ℕ} (h : r < n) (k : ℕ) :
    stripsWeight X n r k =
      stripWeight n (stripCoord X n r) (max (k - 1) r) * stripsWeight X n (r + 1) k :=
  Finset.prod_eq_prod_Ico_succ_bot h _

/-- The product of the strips is lower triangular, and scales the vectors before `r`. -/
theorem strips_mulVec_sub_mem (X : ℕ → ℕ → ℕ → Kˣ) {r d : ℕ} (h : r + d = n) (k : ℕ) :
    (strips X r d : GL (Fin (n + 1)) K).1 *ᵥ unitVec K n k -
        stripsWeight X n r k • unitVec K n k ∈
      Submodule.span K {x | r ≤ k ∧ ∃ j > k, x = unitVec K n j} := by
  induction d generalizing r k with
  | zero =>
    obtain rfl : r = n := h
    simp [strips, stripsWeight]
  | succ d ih =>
    have h1 := ih (r := r + 1) (by omega) k
    have h2 := ih (r := r + 1) (by omega) (k + 1)
    rw [strips_succ, Units.val_mul, ← Matrix.mulVec_mulVec, strip_mulVec _ (by omega),
      stripsWeight_eq_mul X (by omega), Matrix.mulVec_add, Matrix.mulVec_smul, mul_smul,
      add_sub_right_comm, ← smul_sub]
    refine add_mem (Submodule.smul_mem _ _ (Submodule.span_mono ?_ h1)) ?_
    · exact fun x hx => ⟨(Nat.le_succ r).trans hx.1, hx.2⟩
    split_ifs with hk
    · rw [Matrix.mulVec_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [← sub_add_cancel (_ *ᵥ _) (stripsWeight X n (r + 1) (k + 1) • unitVec K n (k + 1))]
      refine add_mem (Submodule.span_mono ?_ h2)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨hk, k + 1, Nat.lt_succ_self k, rfl⟩))
      rintro x ⟨-, j, hj, rfl⟩
      exact ⟨hk, j, by omega, rfl⟩
    · simp

end Published2.FlagTriangle
