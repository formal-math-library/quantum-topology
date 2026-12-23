/-
The state sum of a closed braid as a minor of its coloured Burau matrix.
-/
import Canon.Lemmas.Lescop.ClosurePotential
import Canon.Lemmas.Links3.Burau.Coloured
import Canon.Lemmas.Lescop.StateSumInvariance
import Canon.Published3.Burau.ClosedBraid
import Mathlib.Tactic.Ring

/-!
# The state sum of a closed braid and the Burau minor

The gap matrix of the state sums of a closed braid, transposed, is carried to the coloured Burau
matrix at the inverse squares of the colours by a triangular matrix. So the state sum at the last
strand is a minor of the Burau matrix, and the Conway potential function of the closure diagram is
`Published3.closedBraidPotential`.

* `Published3.ClosedBraid.topSum_last_eq_minor`: the state sum at the last strand.
* `Published3.ClosedBraid.det_colouredBurau`: the determinant of the coloured Burau matrix.
* `Published3.ClosedBraid.closedBraidPotential_eq`: the potential of a closed braid is that state
  sum over `t - t⁻¹`.
-/

namespace Published3.ClosedBraid

open Matrix Finset Lescop Diagram LinkPoly

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The inverse squares of the colours. -/
def invSquares (T : Fin (n + 1) → Rˣ) : Fin (n + 1) → Rˣ := fun k => (T k ^ 2)⁻¹

/-- At a gap and a strand to its right the product of the colours to the left of the gap and of the
inverse squares of those to the left of the strand. -/
def gapStrand (T : Fin (n + 1) → Rˣ) : Matrix (Fin (n + 2)) (Fin (n + 1)) R :=
  of fun g q => if g.val ≤ q.val then leftProd T g * leftProd (invSquares T) q.castSucc else 0

/-- The rows of a product with the transposed gap matrix of a letter. -/
theorem transpose_gapLetter_mul_apply (a : Fin (n + 1 - 1) × Bool) (T : Fin (n + 1) → Rˣ)
    {m : Type*} (M : Matrix (Fin (n + 2)) m R) (g : Fin (n + 2)) (q : m) :
    ((gapLetter a T)ᵀ * M) g q = if g = midGap a.1 then
        ((aboveUnit a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)))⁻¹ : Rˣ) *
          (cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 0 * M (midGap a.1) q +
            cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 3 * M (cornerGap a.1 3) q +
            cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 1 * M (cornerGap a.1 1) q)
      else M g q := by
  rw [mul_apply]
  simp only [transpose_apply]
  split_ifs with hg
  · subst hg
    simp only [gapLetter, updateCol_self, gapColumn, mul_assoc, add_mul, ← mul_sum,
      sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      mem_univ, if_true]
  · simp [gapLetter, updateCol_ne hg, one_apply]

/-- The rows of a product with a block matrix. -/
theorem mul_blockMat_apply {m : Type*} (M : Matrix m (Fin n) R) (X : Matrix (Fin 2) (Fin 2) R)
    (i : Fin (n - 1)) (g : m) :
    (M * Burau.blockMat X i) g = Burau.blockFun Xᵀ i (M g) := by
  rw [← Burau.blockMat_mulVec, ← Burau.blockMat_transpose, mulVec_transpose]
  rfl

theorem transpose_gapLetter_mul_gapStrand (i : Fin (n + 1 - 1)) (b : Bool)
    (T : Fin (n + 1) → Rˣ) :
    (gapLetter (i, b) T)ᵀ * gapStrand (coloursBelow (i, b) T) =
      gapStrand T * Burau.blockMat (colouredBurauBlock (invSquares T (Burau.lo i))
        (invSquares T (Burau.hi i)) b) i := by
  have hne := Burau.lo_ne_hi i
  obtain ⟨-, v3, v1⟩ := cornerGap_val i
  have hlo : (Burau.lo i).val = i.val := rfl
  have hhi : (Burau.hi i).val = i.val + 1 := rfl
  have hmv : (midGap i).val = i.val + 1 := rfl
  have g3 : cornerGap i 3 = (Burau.lo i).castSucc := Fin.ext rfl
  have gm : midGap i = (Burau.lo i).succ := Fin.ext rfl
  have gm' : (Burau.hi i).castSucc = midGap i := Fin.ext rfl
  have g1 : cornerGap i 1 = (Burau.hi i).succ := Fin.ext rfl
  have hne3 : cornerGap i 3 ≠ midGap i := fun e => by
    have := congrArg Fin.val e
    rw [v3, hmv] at this
    omega
  have hne1 : cornerGap i 1 ≠ midGap i := fun e => by
    have := congrArg Fin.val e
    rw [v1, hmv] at this
    omega
  -- the products at the gaps
  have mid : ∀ U : Fin (n + 1) → Rˣ, leftProd U (midGap i) =
      leftProd U (cornerGap i 3) * (U (Burau.lo i) : R) := fun U => by
    rw [gm, leftProd_succ, g3]
  have right : ∀ U : Fin (n + 1) → Rˣ, leftProd U (cornerGap i 1) =
      leftProd U (cornerGap i 3) * (U (Burau.lo i) : R) * (U (Burau.hi i) : R) := fun U => by
    rw [g1, leftProd_succ, gm', mid]
  have below : ∀ U : Fin (n + 1) → Rˣ, ∀ g, leftProd (coloursBelow (i, b) U) g =
      if g = midGap i then leftProd U (cornerGap i 3) * (U (Burau.hi i) : R)
      else leftProd U g := fun U g => by
    split_ifs with h
    · rw [h, mid, leftProd_coloursBelow (i, b) U hne3]
      simp [coloursBelow]
    · exact leftProd_coloursBelow (i, b) U h
  have hsq : invSquares (coloursBelow (i, b) T) = coloursBelow (i, b) (invSquares T) := rfl
  have hl := Units.mul_inv (T (Burau.lo i))
  have hr := Units.mul_inv (T (Burau.hi i))
  ext g q
  rw [transpose_gapLetter_mul_apply, mul_blockMat_apply]
  have hq : ∀ p : Fin (n + 1), p ≠ Burau.hi i → p.castSucc ≠ midGap i := fun p hp e =>
    hp (Fin.castSucc_injective _ (e.trans gm'.symm))
  have lo3 : leftProd (invSquares T) (Burau.lo i).castSucc =
      leftProd (invSquares T) (cornerGap i 3) := by
    rw [g3]
  have hs : ((invSquares T (Burau.lo i) : Rˣ) : R) = (((T (Burau.lo i))⁻¹ : Rˣ) : R) ^ 2 := by
    simp [invSquares]
  have ht : ((invSquares T (Burau.hi i) : Rˣ) : R) = (((T (Burau.hi i))⁻¹ : Rˣ) : R) ^ 2 := by
    simp [invSquares]
  have hs' : (((invSquares T (Burau.lo i))⁻¹ : Rˣ) : R) = (T (Burau.lo i) : R) ^ 2 := by
    simp [invSquares]
  have c30 : (3 : ZMod 4) ≠ 0 := by decide
  have c31 : (3 : ZMod 4) ≠ 1 := by decide
  have c32 : (3 : ZMod 4) ≠ 2 := by decide
  have c10 : (1 : ZMod 4) ≠ 0 := by decide
  by_cases hg : g = midGap i
  · subst hg
    by_cases h1 : q = Burau.lo i
    · subst h1
      rw [Burau.blockFun_lo]
      simp only [gapStrand, of_apply, hsq, below, hne3, hne1, hq _ hne, gm', mid, right, v1, v3,
        hmv, hlo, hhi, lo3, if_true, if_false, transpose_apply]
      cases b <;>
        simp [colouredBurauBlock, aboveUnit, cornerWeight, hs, hs', c30, c31, c32, c10] <;> grind
    by_cases h2 : q = Burau.hi i
    · subst h2
      rw [Burau.blockFun_hi]
      simp only [gapStrand, of_apply, hsq, below, hne3, hne1, gm', mid, right, v1, v3, hmv, hlo,
        hhi, lo3, if_true, if_false, transpose_apply]
      cases b <;>
        simp [colouredBurauBlock, aboveUnit, cornerWeight, hs, ht, hs', c30, c31, c32, c10] <;>
          grind
    · rw [Burau.blockFun_of_ne _ _ _ h1 h2]
      simp only [gapStrand, of_apply, hsq, below, hne3, hne1, hq _ h2, mid, right, v1, v3, hmv,
        if_true, if_false]
      have hq1 : q.val ≠ i.val := fun h => h1 (Fin.ext h)
      have hq2 : q.val ≠ i.val + 1 := fun h => h2 (Fin.ext h)
      by_cases hi : i.val + 1 ≤ q.val
      · simp only [hi, show i.val ≤ q.val by omega, show i.val + 2 ≤ q.val by omega, if_true]
        cases b <;> simp [aboveUnit, cornerWeight, c30, c31, c32, c10] <;> grind
      · simp [hi, show ¬ i.val ≤ q.val by omega, show ¬ i.val + 2 ≤ q.val by omega]
  · rw [if_neg hg]
    have hgv : g.val ≠ i.val + 1 := fun h => hg (Fin.ext h)
    have hiff : g.val ≤ i.val + 1 ↔ g.val ≤ i.val := by omega
    by_cases h1 : q = Burau.lo i
    · subst h1
      rw [Burau.blockFun_lo]
      simp only [gapStrand, of_apply, hsq, below, hg, hq _ hne, gm', mid, hlo, hhi, hiff, lo3,
        if_false, transpose_apply]
      by_cases hgi : g.val ≤ i.val
      · cases b <;> simp [hgi, colouredBurauBlock, hs, hs'] <;> grind
      · simp [hgi]
    by_cases h2 : q = Burau.hi i
    · subst h2
      rw [Burau.blockFun_hi]
      simp only [gapStrand, of_apply, hsq, below, hg, gm', mid, hlo, hhi, hiff, lo3, if_false,
        if_true, transpose_apply]
      by_cases hgi : g.val ≤ i.val
      · cases b <;> simp [hgi, colouredBurauBlock, hs, ht, hs'] <;> grind
      · simp [hgi]
    · rw [Burau.blockFun_of_ne _ _ _ h1 h2]
      simp only [gapStrand, of_apply, hsq, below, hg, hq _ h2, if_false]

/-- The gap matrix of a word, transposed. -/
theorem transpose_gapMatrix_mul_gapStrand : ∀ (w : List (Fin (n + 1 - 1) × Bool))
    (T : Fin (n + 1) → Rˣ), (gapMatrix w T)ᵀ * gapStrand (coloursAfter w T) =
      gapStrand T * colouredBurau (invSquares T) w
  | [], T => by simp [gapMatrix, coloursAfter, colouredBurau]
  | (i, b) :: w, T => by
    rw [gapMatrix, transpose_mul, coloursAfter, Matrix.mul_assoc,
      transpose_gapMatrix_mul_gapStrand w, ← Matrix.mul_assoc, transpose_gapLetter_mul_gapStrand,
      colouredBurau, Matrix.mul_assoc]
    rfl

/-- The minor of the gap matrix less one that is left of the sum at the last strand. -/
def gapMinor (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ) :
    Matrix (Fin n) (Fin n) R :=
  (gapMatrix w T - 1).submatrix (fun k => k.castSucc.castSucc) (fun k => k.succ.castSucc)

theorem topSum_last_eq_det (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ) :
    topSum w T (Fin.last n) = (aboveProd w T : R) * (gapMinor w T).det := by
  rw [topSum_eq_det, det_succ_column _ (Fin.last (n + 1)), Finset.sum_eq_single (Fin.last (n + 1))]
  rotate_left
  · intro g _ hg
    rw [withColumns_last, Fin.succ_last, Pi.single_eq_of_ne hg]
    simp
  · simp
  rw [withColumns_last, Fin.succ_last, Pi.single_eq_same, Fin.succAbove_last,
    det_succ_column _ 0, Finset.sum_eq_single (Fin.last n)]
  rotate_left
  · intro g _ hg
    rw [submatrix_apply, Fin.castSucc_zero, withColumns_zero,
      Pi.single_eq_of_ne fun e => hg (Fin.castSucc_injective _ e)]
    simp
  · simp
  rw [submatrix_apply, Fin.castSucc_zero, withColumns_zero, Pi.single_eq_same, submatrix_submatrix]
  have h : (withColumns (gapMatrix w T - 1) (Pi.single (Fin.last n).castSucc 1)
      (Pi.single (Fin.last (n + 1)) 1)).submatrix (Fin.castSucc ∘ (Fin.last n).succAbove)
        (Fin.castSucc ∘ Fin.succAbove 0) = gapMinor w T := by
    ext k j
    rw [submatrix_apply, withColumns_of_ne, gapMinor, submatrix_apply, Function.comp_apply,
      Function.comp_apply, Fin.succAbove_last, Fin.succAbove_zero]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
      omega
  rw [h]
  have hsq : ((-1 : R)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h2 : ((-1 : R)) ^ ((Fin.last (n + 1) : ℕ) + (Fin.last (n + 1) : ℕ)) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [h2]
  simp only [Fin.val_last, Fin.val_zero, add_zero, mul_one, one_mul]
  linear_combination ((aboveProd w T : R) * (gapMinor w T).det) * hsq

/-- The first product is empty. -/
theorem leftProd_zero (T : Fin (n + 1) → Rˣ) : leftProd T 0 = 1 := by
  simp [leftProd]

/-- Two triangular matrices carry the minor of the gap matrix, transposed, to that of the Burau
matrix. -/
theorem transpose_gapMinor_mul {w : List (Fin (n + 1 - 1) × Bool)} {T : Fin (n + 1) → Rˣ}
    (hT : coloursAfter w T = T) :
    (gapMinor w T)ᵀ *
        (gapStrand T).submatrix (fun k : Fin n => k.castSucc.castSucc) Fin.castSucc =
      (of fun k p : Fin n => if p.val ≤ k.val then
          leftProd T k.succ.castSucc * leftProd (invSquares T) p.castSucc.castSucc else 0) *
        (1 - colouredBurau (invSquares T) w).submatrix Fin.castSucc Fin.castSucc := by
  set B := colouredBurau (invSquares T) w
  have key : ((gapMatrix w T)ᵀ - 1) * gapStrand T = gapStrand T * (B - 1) := by
    have h := transpose_gapMatrix_mul_gapStrand w T
    rw [hT] at h
    rw [Matrix.sub_mul, h, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
  ext k q
  -- the row of the first gap
  have h0 : ∑ p, leftProd (invSquares T) p.castSucc * (B - 1) p q.castSucc = 0 := by
    have h := congrFun (congrFun key 0) q.castSucc
    rw [mul_apply, mul_apply] at h
    rw [Finset.sum_eq_zero] at h
    · simpa [gapStrand, leftProd_zero] using h.symm
    · intro g _
      rw [Matrix.sub_apply, transpose_apply, gapMatrix_outer w T g 0 (Or.inl rfl), one_apply]
      simp [eq_comm]
  have h1 := congrFun (congrFun key k.succ.castSucc) q.castSucc
  have h2 : (((gapMatrix w T)ᵀ - 1) * gapStrand T : Matrix (Fin (n + 2)) (Fin (n + 1)) R)
        k.succ.castSucc q.castSucc =
      ((gapMinor w T)ᵀ * (gapStrand T).submatrix (fun k : Fin n => k.castSucc.castSucc)
        Fin.castSucc : Matrix (Fin n) (Fin n) R) k q := by
    rw [mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, mul_apply]
    have e1 : gapStrand T (Fin.last (n + 1)) q.castSucc = 0 := by
      simp [gapStrand]
    have e2 : gapStrand T (Fin.last n).castSucc q.castSucc = 0 := by
      simp [gapStrand]
    rw [e1, e2, mul_zero, mul_zero, add_zero, add_zero]
    refine sum_congr rfl fun h _ => ?_
    simp [gapMinor, one_apply, eq_comm]
  rw [← h2, h1, mul_apply, mul_apply]
  rw [Fin.sum_univ_castSucc] at h0 ⊢
  have hk : ¬ n ≤ k.val := not_le.2 k.isLt
  have e3 : gapStrand T k.succ.castSucc (Fin.last n) =
      leftProd T k.succ.castSucc * leftProd (invSquares T) (Fin.last n).castSucc := by
    simp [gapStrand, k.isLt]
  rw [e3, mul_assoc, eq_neg_of_add_eq_zero_right h0, mul_neg, mul_sum, ← sub_eq_add_neg,
    ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  have e4 : (1 - B) p.castSucc q.castSucc = -(B - 1) p.castSucc q.castSucc := by
    rw [← neg_sub, Matrix.neg_apply]
  by_cases hp : p ≤ k
  · simp [gapStrand, hp, not_lt.2 (Fin.le_def.1 hp), e4]
    ring
  · simp [gapStrand, hp, Fin.lt_def.1 (not_le.1 hp)]
    ring

/-- **The sum at the last strand is the minor of the coloured Burau matrix.** -/
theorem topSum_last_eq_minor {w : List (Fin (n + 1 - 1) × Bool)} {T : Fin (n + 1) → Rˣ}
    (hT : coloursAfter w T = T) :
    topSum w T (Fin.last n) = (aboveProd w T : R) * (∏ k : Fin n, (T k.castSucc : R)) *
      ((1 - colouredBurau (invSquares T) w).submatrix Fin.castSucc Fin.castSucc).det := by
  have h := congrArg Matrix.det (transpose_gapMinor_mul hT)
  -- the determinants of the two triangular matrices
  obtain ⟨u, hu⟩ : ∃ u : Rˣ, (u : R) = ∏ k : Fin n,
      leftProd T k.castSucc.castSucc * leftProd (invSquares T) k.castSucc.castSucc :=
    ⟨∏ k : Fin n, _ * _, by simp only [Units.coe_prod, Units.val_mul]; rfl⟩
  have h1 : ((gapStrand T).submatrix (fun k : Fin n => k.castSucc.castSucc)
      Fin.castSucc).det = u := by
    rw [det_of_isUpperTriangular fun k q hkq => ?_, hu]
    · exact prod_congr rfl fun k _ => by simp [gapStrand]
    · have : q < k := hkq
      simp [gapStrand, this]
  have h2 : (of fun k p : Fin n => if p.val ≤ k.val then
        leftProd T k.succ.castSucc * leftProd (invSquares T) p.castSucc.castSucc else 0).det =
      u * ∏ k : Fin n, (T k.castSucc : R) := by
    rw [det_of_isLowerTriangular _ fun k q hkq => ?_, hu, ← prod_mul_distrib]
    · refine prod_congr rfl fun k _ => ?_
      rw [of_apply, if_pos le_rfl, ← Fin.succ_castSucc, leftProd_succ]
      ring
    · have : k < q := hkq
      simp [this]
  rw [det_mul, det_mul, det_transpose, h1, h2] at h
  have h3 : (gapMinor w T).det = (∏ k : Fin n, (T k.castSucc : R)) *
      ((1 - colouredBurau (invSquares T) w).submatrix Fin.castSucc Fin.castSucc).det :=
    u.isUnit.mul_right_cancel (by rw [h]; ring)
  rw [topSum_last_eq_det, h3, mul_assoc]


/-- The determinant of a block matrix. -/
theorem det_blockMat (X : Matrix (Fin 2) (Fin 2) R) (i : Fin (n + 1 - 1)) :
    (Burau.blockMat X i : Matrix (Fin (n + 1)) (Fin (n + 1)) R).det = X.det := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by have := i.isLt; omega)
  have hne := Burau.lo_ne_hi i
  have h : (Burau.blockMat X i : Matrix (Fin (m + 2)) (Fin (m + 2)) R) =
      ((1 : Matrix (Fin (m + 2)) (Fin (m + 2)) R).updateCol (Burau.lo i)
        (Pi.single (Burau.lo i) (X 0 0) + Pi.single (Burau.hi i) (X 1 0))).updateCol (Burau.hi i)
        (Pi.single (Burau.lo i) (X 0 1) + Pi.single (Burau.hi i) (X 1 1)) := by
    ext k l
    by_cases h1 : l = Burau.hi i
    · subst h1
      rw [updateCol_self]
      by_cases h2 : k = Burau.lo i
      · subst h2
        simp [Burau.blockMat, hne, hne.symm]
      · by_cases h3 : k = Burau.hi i
        · subst h3
          simp [Burau.blockMat, hne.symm]
        · simp [Burau.blockMat, h2, h3]
    · rw [updateCol_ne h1]
      by_cases h4 : l = Burau.lo i
      · subst h4
        rw [updateCol_self]
        by_cases h2 : k = Burau.lo i
        · subst h2
          simp [Burau.blockMat, hne]
        · by_cases h3 : k = Burau.hi i
          · subst h3
            simp [Burau.blockMat, hne.symm]
          · simp [Burau.blockMat, h2, h3]
      · rw [updateCol_ne h4, one_apply]
        by_cases h2 : k = Burau.lo i
        · subst h2
          simp [Burau.blockMat, h1, h4, Ne.symm h4]
        · by_cases h3 : k = Burau.hi i
          · subst h3
            simp [Burau.blockMat, h1, h4, Ne.symm h1]
          · simp [Burau.blockMat, h2, h3]
  rw [h, det_one_updateCol_updateCol hne, det_fin_two]
  simp [hne, hne.symm]

/-- The determinant of the coloured Burau matrix. -/
theorem det_colouredBurau : ∀ (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ),
    (colouredBurau T w).det = (-1) ^ w.length * (aboveProd w T : R)
  | [], T => by simp [colouredBurau, aboveProd]
  | (i, b) :: w, T => by
    have ih := det_colouredBurau w (T ∘ Braid.BraidGroup.adjSwap (n + 1) i)
    have h : aboveProd w (coloursBelow (i, b) T) =
        aboveProd w (T ∘ Braid.BraidGroup.adjSwap (n + 1) i) := rfl
    rw [colouredBurau, det_mul, det_blockMat, ih, aboveProd, h, List.length_cons, pow_succ]
    cases b <;> simp [colouredBurauBlock, aboveUnit, det_fin_two] <;> ring

/-- The potential of a closed braid is the sum at the last strand over `t - t⁻¹`. -/
theorem closedBraidPotential_eq {K : Type*} [Field K] {w : List (Fin (n + 1 - 1) × Bool)}
    {t : Fin (n + 1) → Kˣ} (ht : coloursAfter w t = t) :
    closedBraidPotential t w =
      topSum w t (Fin.last n) / ((t (Fin.last n) : K) - ((t (Fin.last n))⁻¹ : Kˣ)) := by
  have hsq : ((-1 : K)) ^ w.length * (-1) ^ w.length = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h : ((1 - colouredBurau (invSquares t) w).submatrix Fin.castSucc Fin.castSucc).det =
      burauMinor (fun k => (t k ^ 2)⁻¹) w := rfl
  rw [topSum_last_eq_minor ht, closedBraidPotential, det_colouredBurau, h,
    Units.val_inv_eq_inv_val]
  congr 1
  linear_combination (burauMinor (fun k => (t k ^ 2)⁻¹) w * (∏ k : Fin n, (t k.castSucc : K)) *
    (aboveProd w t : K)) * hsq

/-- The closure of one strand has the sum `1`. -/
theorem topSum_one_strand (T : Fin (0 + 1) → Rˣ) :
    topSum ([] : List (Fin (0 + 1 - 1) × Bool)) T (Fin.last 0) = 1 := by
  rw [topSum_last_eq_minor rfl]
  simp [aboveProd]

/-- **The state sums of the closure diagram at all arcs** are multiples of `x - x⁻¹`, with the
potential of the closed braid as their common factor. -/
theorem hasFactor {K : Type*} [Field K] {w : List (Fin (n + 1 - 1) × Bool)}
    {X : (Braid.closureDiagram w).Component → Kˣ}
    {lab : Fin (n + 1) → (Braid.closureDiagram w).Component} (hlab : Function.Surjective lab)
    (hT : coloursAfter w (X ∘ lab) = X ∘ lab)
    (hx : IsColouring w (X ∘ lab) fun d => X ((Braid.closureDiagram w).componentOf d))
    (hne : (X (lab (Fin.last n)) : K) - ((X (lab (Fin.last n)))⁻¹ : Kˣ) ≠ 0) :
    HasFactor (Braid.closureDiagram w) (Braid.closureOrientation w) X
      (closedBraidPotential (X ∘ lab) w) := by
  intro b
  rw [closedBraidPotential_eq hT, div_mul_eq_mul_div]
  refine (eq_div_iff hne).2 ?_
  rcases b with b | i
  · exact potentialSum_mul_eq hT hx b
  have hl : (Braid.closureDiagram w).loops ≠ 0 := i.pos.ne'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun a => a.1.elim0
    have hl1 : (Braid.closureDiagram ([] : List (Fin (0 + 1 - 1) × Bool))).loops = 1 := by
      rw [Braid.loops_closureDiagram_eq_natCard]
      exact Nat.card_eq_one_iff_unique.2
        ⟨⟨fun p q => Subtype.ext (Fin.ext (by omega))⟩, ⟨0, fun j => j.elim0⟩⟩
    obtain ⟨p, hp⟩ := hlab ((Braid.closureDiagram _).loopComponent i)
    have h1 : potentialSum (Braid.closureDiagram _) (Braid.closureOrientation _)
        (fun d => X ((Braid.closureDiagram _).componentOf d)) (Sum.inr i) = 1 := by
      rw [potentialSum, if_pos ⟨rfl, hl1⟩]
    rw [h1, topSum_one_strand, Sum.elim_inr, ← hp, show p = Fin.last 0 from Fin.ext (by omega)]
  · have h1 : potentialSum (Braid.closureDiagram w) (Braid.closureOrientation w)
        (fun d => X ((Braid.closureDiagram w).componentOf d)) (Sum.inr i) = 0 := by
      refine if_neg ?_
      rintro ⟨h0, h1⟩
      obtain rfl : w = [] := List.eq_nil_of_length_eq_zero h0
      rw [Braid.loops_closureDiagram_eq_natCard] at h1
      have := (Nat.card_eq_one_iff_unique.1 h1).1
      have h2 := this.elim ⟨0, fun j => j.elim0⟩ ⟨Fin.last n, fun j => j.elim0⟩
      simp [Fin.ext_iff, hn.ne] at h2
    rw [h1, topSum_eq_zero_of_loops hn hl, zero_mul, zero_mul]

/-- The strands at the top of a word are labelled by the components of the closure diagram: the
strand that arrives at a corner of a letter lies on the component of the dart there. -/
theorem exists_label (w : List (Fin (n + 1 - 1) × Bool)) :
    ∃ lab : Fin (n + 1) → (Braid.closureDiagram w).Component, Function.Surjective lab ∧
      (∀ p q, lab p = lab q ↔ (Braid.strandPerm w).SameCycle p q) ∧
      ∀ j : Fin w.length,
        lab ((Braid.strandPerm (w.take j))⁻¹ (Burau.lo (w.get j).1)) =
            (Braid.closureDiagram w).componentOf (j, 2) ∧
          lab ((Braid.strandPerm (w.take j))⁻¹ (Burau.hi (w.get j).1)) =
            (Braid.closureDiagram w).componentOf (j, 1) := by
  obtain ⟨lab, hsurj, hiff, h⟩ := exists_componentLabel (R := ℚ) w
  let num : (Braid.closureDiagram w).Component → ℚˣ := fun a =>
    Units.mk0 (((Fintype.equivFin _ a).val : ℚ) + 1) (by positivity)
  have hnum : Function.Injective num := fun a b hab => by
    simpa [num, Fin.val_inj] using hab
  refine ⟨lab, hsurj, hiff, fun j => ?_⟩
  obtain ⟨h2, h1, -, -⟩ := (h num).2 j
  rw [coloursAfter_eq] at h2 h1
  exact ⟨(hnum h2).symm, (hnum h1).symm⟩

/-- Variables on the components give colours of the strands that come back below the word, and a
colouring of the darts. -/
theorem isColouring {w : List (Fin (n + 1 - 1) × Bool)}
    {lab : Fin (n + 1) → (Braid.closureDiagram w).Component}
    (hiff : ∀ p q, lab p = lab q ↔ (Braid.strandPerm w).SameCycle p q)
    (h : ∀ j : Fin w.length,
      lab ((Braid.strandPerm (w.take j))⁻¹ (Burau.lo (w.get j).1)) =
          (Braid.closureDiagram w).componentOf (j, 2) ∧
        lab ((Braid.strandPerm (w.take j))⁻¹ (Burau.hi (w.get j).1)) =
          (Braid.closureDiagram w).componentOf (j, 1))
    (X : (Braid.closureDiagram w).Component → Rˣ) : coloursAfter w (X ∘ lab) = X ∘ lab ∧
      IsColouring w (X ∘ lab) fun d => X ((Braid.closureDiagram w).componentOf d) := by
  refine ⟨funext fun q => ?_, fun j => ?_⟩
  · rw [coloursAfter_eq]
    exact congrArg X ((hiff _ _).2 ⟨1, by simp⟩)
  · simp only [coloursAfter_eq, Function.comp_apply]
    obtain ⟨h2, h1⟩ := h j
    exact ⟨congrArg X h2.symm, congrArg X h1.symm,
      congrArg X ((Braid.closureDiagram w).componentOf_opp (j, 2)),
      congrArg X ((Braid.closureDiagram w).componentOf_opp (j, 1))⟩

end Published3.ClosedBraid
