/-
The matrix of a chain of framed meridians, its continuants, inverse and inertia.
-/
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.NumberTheory.DedekindReciprocity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The matrix of a chain

For integers `a 0, …, a (n - 1)` the matrix of the chain has these numbers on its diagonal and
ones beside it: it is the linking matrix of a chain of unknots with these framings, each the
meridian of the one before. The product of the matrices `!![a i, -1; 1, 0]` applied to
`!![1, 0; 0, -1]` carries the numerator and the denominator of the continued fraction
`a 0 - 1 / (a 1 - ⋯)` in its first column.

## Main definitions

* `Matrix.chain a`: the matrix of the chain.
* `Matrix.chainState a`: the product of two by two matrices.
* `Matrix.IsChainRegular a`: no tail of the continued fraction has numerator zero.

## Main results

* `Matrix.det_chain`, `Matrix.chain_inv_apply`: the determinant and the corners of the inverse.
* `Matrix.chain_dedekind`: the trace and the corners of the inverse less three signatures give a
  Dedekind sum.
* `Matrix.exists_chain_fraction`: every fraction has a regular chain.
-/

open Matrix Finset

namespace Matrix

variable {n : ℕ}

/-- The matrix of a chain: `a` on the diagonal and ones beside it. -/
def chain (a : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j then a i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

/-- The product of the two by two matrices of a continued fraction. -/
def chainState : {n : ℕ} → (Fin n → ℤ) → Matrix (Fin 2) (Fin 2) ℤ
  | 0, _ => !![1, 0; 0, -1]
  | _ + 1, a => !![a 0, -1; 1, 0] * chainState (Fin.tail a)

/-- The numerator of the continued fraction of a chain is not zero, and so for every tail. -/
def IsChainRegular : {n : ℕ} → (Fin n → ℤ) → Prop
  | 0, _ => True
  | _ + 1, a => chainState a 0 0 ≠ 0 ∧ IsChainRegular (Fin.tail a)

/-- The matrix of a chain is symmetric. -/
theorem chain_isSymm (a : Fin n → ℤ) : (chain a).IsSymm := by
  ext i j
  simp only [transpose_apply, chain, of_apply]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    exact if_congr (or_comm) rfl rfl

/-- The first row of the product. -/
theorem chainState_zero_apply (a : Fin (n + 1) → ℤ) (j : Fin 2) :
    chainState a 0 j = a 0 * chainState (Fin.tail a) 0 j - chainState (Fin.tail a) 1 j := by
  simp [chainState, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

/-- The second row of the product. -/
theorem chainState_one_apply (a : Fin (n + 1) → ℤ) (j : Fin 2) :
    chainState a 1 j = chainState (Fin.tail a) 0 j := by
  simp [chainState, Matrix.mul_apply, Fin.sum_univ_two]

/-- The product has determinant `-1`. -/
theorem chainState_det (a : Fin n → ℤ) :
    chainState a 0 0 * chainState a 1 1 - chainState a 1 0 * chainState a 0 1 = -1 := by
  induction n with
  | zero => simp [chainState]
  | succ n ih =>
    rw [chainState_zero_apply, chainState_zero_apply, chainState_one_apply, chainState_one_apply]
    linear_combination ih (Fin.tail a)

/-- The corner entry of the matrix of a chain is the first framing. -/
theorem chain_zero_zero (a : Fin (n + 1) → ℤ) : chain a 0 0 = a 0 := by simp [chain]

/-- Leaving out the first row and column gives the matrix of the tail. -/
theorem chain_succ_succ (a : Fin (n + 1) → ℤ) (i j : Fin n) :
    chain a i.succ j.succ = chain (Fin.tail a) i j := by
  simp [chain, Fin.tail]

/-- The first row of the matrix of a chain has a one next to the diagonal and zeros after it. -/
theorem chain_zero_succ (a : Fin (n + 1) → ℤ) (j : Fin n) :
    chain a 0 j.succ = if (j : ℕ) = 0 then 1 else 0 := by
  simp [chain, (Fin.succ_ne_zero j).symm, Fin.val_succ]

/-- The first column of the matrix of a chain has a one next to the diagonal and zeros after it. -/
theorem chain_succ_zero (a : Fin (n + 1) → ℤ) (j : Fin n) :
    chain a j.succ 0 = if (j : ℕ) = 0 then 1 else 0 := by
  rw [(chain_isSymm a).apply 0 j.succ, chain_zero_succ]

/-- The rows of a chain applied to a vector: the first one. -/
theorem chain_mulVec_zero (a : Fin (n + 2) → ℤ) (v : Fin (n + 2) → ℝ) :
    ((chain a).map (Int.cast : ℤ → ℝ) *ᵥ v) 0 = a 0 * v 0 + v 1 := by
  rw [mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h : ∀ j : Fin n, chain a 0 j.succ.succ = 0 := fun j => by
    rw [chain_zero_succ]; simp
  have h1 : chain a 0 1 = 1 := by
    rw [show (1 : Fin (n + 2)) = Fin.succ 0 from rfl, chain_zero_succ]; simp
  simp [chain_zero_zero, h1, h]

/-- The rows of a chain applied to a vector: the later ones. -/
theorem chain_mulVec_succ (a : Fin (n + 2) → ℤ) (v : Fin (n + 2) → ℝ) (i : Fin (n + 1)) :
    ((chain a).map (Int.cast : ℤ → ℝ) *ᵥ v) i.succ =
      (if i = 0 then v 0 else 0) +
        ((chain (Fin.tail a)).map (Int.cast : ℤ → ℝ) *ᵥ Fin.tail v) i := by
  rw [mulVec, mulVec, dotProduct, dotProduct, Fin.sum_univ_succ]
  simp only [map_apply, chain_succ_zero, chain_succ_succ, Fin.tail]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;> simp

/-- The solutions of the chain for the first and for the last unit vector, at the ends. -/
theorem exists_chain_solutions :
    ∀ {n : ℕ} (a : Fin (n + 1) → ℤ), IsChainRegular a →
      ∃ x y : Fin (n + 1) → ℝ,
        (chain a).map (Int.cast : ℤ → ℝ) *ᵥ x = Pi.single 0 1 ∧
        (chain a).map (Int.cast : ℤ → ℝ) *ᵥ y = Pi.single (Fin.last n) 1 ∧
        x 0 = chainState a 1 0 / chainState a 0 0 ∧
        y (Fin.last n) = chainState a 0 1 / chainState a 0 0 ∧
        x (Fin.last n) = (-1) ^ n / (chainState a 0 0 : ℝ) ∧
        y 0 = (-1) ^ n / (chainState a 0 0 : ℝ)
  | 0, a, h => by
    have e00 : chainState a 0 0 = a 0 := by simp [chainState]
    have e10 : chainState a 1 0 = 1 := by simp [chainState]
    have e01 : chainState a 0 1 = 1 := by simp [chainState]
    have ha : (a 0 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (e00 ▸ h.1)
    have hv : (chain a).map (Int.cast : ℤ → ℝ) *ᵥ (fun _ => (a 0 : ℝ)⁻¹) = Pi.single 0 1 := by
      ext i
      fin_cases i
      simp [mulVec, dotProduct, chain_zero_zero, ha]
    refine ⟨fun _ => (a 0 : ℝ)⁻¹, fun _ => (a 0 : ℝ)⁻¹, hv, hv, ?_, ?_, ?_, ?_⟩ <;>
      simp [e00, e10, e01, one_div]
  | n + 1, a, h => by
    obtain ⟨x, y, hx, hy, hx0, hyl, hxl, hy0⟩ := exists_chain_solutions (Fin.tail a) h.2
    set P := chainState (Fin.tail a) 0 0 with hP
    set Q := chainState (Fin.tail a) 1 0 with hQ
    set R := chainState (Fin.tail a) 0 1 with hR
    set S := chainState (Fin.tail a) 1 1 with hS
    have h00 : chainState a 0 0 = a 0 * P - Q := chainState_zero_apply a 0
    have h01 : chainState a 0 1 = a 0 * R - S := chainState_zero_apply a 1
    have h10 : chainState a 1 0 = P := chainState_one_apply a 0
    have hne : ((a 0 : ℝ) * P - Q) ≠ 0 := by exact_mod_cast h00 ▸ h.1
    have hPne : (P : ℝ) ≠ 0 := Int.cast_ne_zero.2 h.2.1
    have hdet : (P : ℝ) * S - Q * R = -1 := by
      exact_mod_cast chainState_det (Fin.tail a)
    set c : ℝ := P / (a 0 * P - Q) with hc
    set d : ℝ := (-1) ^ (n + 1) / (a 0 * P - Q) with hd
    have hlast : Fin.last (n + 1) = (Fin.last n).succ := (Fin.succ_last n).symm
    refine ⟨Fin.cons c (-c • x), Fin.cons d (y - d • x), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · rw [chain_mulVec_zero, Fin.cons_zero, show (1 : Fin (n + 2)) = Fin.succ 0 from rfl,
          Fin.cons_succ, Pi.smul_apply, smul_eq_mul, hx0, Pi.single_eq_same]
        rw [hc]
        field_simp
        ring_nf
      · rw [chain_mulVec_succ, Fin.cons_zero, Fin.tail_cons, mulVec_smul, hx, Pi.smul_apply,
          Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk]
    · ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · rw [chain_mulVec_zero, Fin.cons_zero, show (1 : Fin (n + 2)) = Fin.succ 0 from rfl,
          Fin.cons_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx0, hy0,
          Pi.single_eq_of_ne (by rw [hlast]; exact (Fin.succ_ne_zero _).symm), hd, pow_succ]
        field_simp
        ring
      · rw [chain_mulVec_succ, Fin.cons_zero, Fin.tail_cons, mulVec_sub, mulVec_smul, hx, hy,
          Pi.sub_apply, Pi.smul_apply, hlast,
          show (Pi.single (Fin.last n).succ (1 : ℝ) : Fin (n + 2) → ℝ) k.succ =
            (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) k from by simp [Pi.single_apply]]
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk]
    · rw [Fin.cons_zero, h10, h00, hc]
      push_cast
      rfl
    · rw [hlast, Fin.cons_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hyl, hxl, h01, h00, hd,
        pow_succ]
      push_cast
      have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
      have hsq' : (((-1 : ℝ) ^ n) ^ 2) = 1 := by rw [sq, hsq]
      have hne' : (P : ℝ) * a 0 - Q ≠ 0 := by rw [mul_comm]; exact hne
      field_simp
      rw [hsq']
      field_simp
      linear_combination hdet
    · rw [hlast, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, hxl, h00, hc, pow_succ]
      push_cast
      field_simp
    · rw [Fin.cons_zero, h00, hd]
      push_cast
      rfl

/-- Completing the square in the first variable of a regular chain. -/
theorem exists_chain_congr (a : Fin (n + 2) → ℤ) (h : IsChainRegular a) :
    ∃ U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, U.det = 1 ∧
      let B := Uᵀ * (chain a).map (Int.cast : ℤ → ℝ) * U
      B 0 0 = (chainState a 0 0 : ℝ) / chainState (Fin.tail a) 0 0 ∧
        (∀ i : Fin (n + 1), B 0 i.succ = 0 ∧ B i.succ 0 = 0) ∧
          ∀ i j : Fin (n + 1), B i.succ j.succ =
            (chain (Fin.tail a)).map (Int.cast : ℤ → ℝ) i j := by
  obtain ⟨x, -, hx, -, hx0, -⟩ := exists_chain_solutions (Fin.tail a) h.2
  set B := (chain a).map (Int.cast : ℤ → ℝ) with hB
  have hP : (chainState (Fin.tail a) 0 0 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h.2.1
  set u : Fin (n + 2) → ℝ := Fin.cons 1 (-x) with hu
  set w : ℝ := (chainState a 0 0 : ℝ) / chainState (Fin.tail a) 0 0 with hw
  have hBu : B *ᵥ u = Pi.single 0 w := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · rw [hB, chain_mulVec_zero, hu, Fin.cons_zero, show (1 : Fin (n + 2)) = Fin.succ 0 from rfl,
        Fin.cons_succ, Pi.neg_apply, hx0, Pi.single_eq_same, hw,
        show chainState a 0 0 = a 0 * _ - _ from chainState_zero_apply a 0]
      push_cast
      field_simp
      ring
    · rw [hB, chain_mulVec_succ, hu, Fin.cons_zero, Fin.tail_cons, mulVec_neg, hx, Pi.neg_apply,
        Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk]
  let U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun i j => if j = 0 then u i else if i = j then 1 else 0
  have hUcol : ∀ i j, (B * U) i j = if j = 0 then (B *ᵥ u) i else B i j := fun i j => by
    by_cases hj : j = 0
    · simp [hj, U, Matrix.mul_apply, mulVec, dotProduct]
    · simp [hj, U, Matrix.mul_apply]
  have hUrow : ∀ (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) i j,
      (Uᵀ * M) i j = if i = 0 then (u ᵥ* M) j else M i j := fun M i j => by
    by_cases hi : i = 0
    · simp [hi, U, Matrix.mul_apply, vecMul, dotProduct]
    · simp [hi, U, Matrix.mul_apply]
  have hsymm : Bᵀ = B := by
    rw [hB, ← Matrix.transpose_map, (chain_isSymm a).eq]
  have huB : u ᵥ* B = Pi.single 0 w := by rw [← hBu, ← mulVec_transpose, hsymm]
  refine ⟨U, ?_, ?_⟩
  · rw [det_of_isLowerTriangular U fun i j hij => ?_]
    · refine Finset.prod_eq_one fun i _ => ?_
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;> simp [U, hu, Fin.succ_ne_zero]
    · have hj : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
      simp [U, hj, (ne_of_lt (show i < j from hij))]
  · simp only [Matrix.mul_assoc]
    refine ⟨?_, fun i => ⟨?_, ?_⟩, fun i j => ?_⟩
    · rw [hUrow, if_pos rfl, vecMul, dotProduct,
        Finset.sum_eq_single 0 (fun k _ hk => by rw [hUcol, if_pos rfl, hBu, Pi.single_eq_of_ne hk,
          mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hUcol, if_pos rfl, hBu,
        Pi.single_eq_same, hu, Fin.cons_zero, one_mul]
    · rw [hUrow, if_pos rfl]
      have e : (u ᵥ* (B * U)) i.succ = (u ᵥ* B) i.succ := by
        simp [vecMul, dotProduct, hUcol, Fin.succ_ne_zero]
      rw [e, huB, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
    · rw [hUrow, if_neg (Fin.succ_ne_zero i), hUcol, if_pos rfl, hBu,
        Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
    · rw [hUrow, if_neg (Fin.succ_ne_zero i), hUcol, if_neg (Fin.succ_ne_zero j), hB, map_apply,
        chain_succ_succ, map_apply]

/-- A congruence splits the first coordinate of a regular chain off. -/
theorem exists_chain_blocks (a : Fin (n + 2) → ℤ) (h : IsChainRegular a) :
    ∃ (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (e : Fin 1 ⊕ Fin (n + 1) ≃ Fin (n + 2)),
      U.det = 1 ∧ (Uᵀ * (chain a).map (Int.cast : ℤ → ℝ) * U).submatrix e e =
        fromBlocks (Matrix.of fun _ _ : Fin 1 =>
          (chainState a 0 0 : ℝ) / chainState (Fin.tail a) 0 0) 0 0
          ((chain (Fin.tail a)).map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨U, hU, h0, hz, hs⟩ := exists_chain_congr a h
  refine ⟨U, finSumFinEquiv.trans (finCongr (by omega)), hU, ?_⟩
  have e1 : ∀ i : Fin 1,
      finSumFinEquiv.trans (finCongr (show 1 + (n + 1) = n + 2 by omega)) (Sum.inl i) = 0 :=
    fun i => Fin.ext (by simp)
  have e2 : ∀ i : Fin (n + 1),
      finSumFinEquiv.trans (finCongr (show 1 + (n + 1) = n + 2 by omega)) (Sum.inr i) = i.succ :=
    fun i => Fin.ext (by simp)
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rw [submatrix_apply, e1, e1, h0, fromBlocks_apply₁₁, of_apply]
  · rw [submatrix_apply, e1, e2, (hz j).1, fromBlocks_apply₁₂, zero_apply]
  · rw [submatrix_apply, e2, e1, (hz i).2, fromBlocks_apply₂₁, zero_apply]
  · rw [submatrix_apply, e2, e2, hs, fromBlocks_apply₂₂]

/-- The determinant of the real matrix of a regular chain. -/
theorem det_chain_map : ∀ {n : ℕ} (a : Fin n → ℤ), IsChainRegular a →
    ((chain a).map (Int.cast : ℤ → ℝ)).det = chainState a 0 0
  | 0, a, _ => by simp [chainState]
  | 1, a, _ => by simp [det_unique, chain_zero_zero, chainState]
  | n + 2, a, h => by
    have ih := det_chain_map (Fin.tail a) h.2
    obtain ⟨U, e, hU, he⟩ := exists_chain_blocks a h
    have hd := congrArg Matrix.det he
    rw [det_submatrix_equiv_self, det_mul, det_mul, det_transpose, hU, one_mul, mul_one,
      det_fromBlocks_zero₁₂, det_fin_one, of_apply, ih,
      div_mul_cancel₀ _ (Int.cast_ne_zero.2 h.2.1)] at hd
    exact hd

/-- The signature of a regular chain, one entry at a time. -/
theorem signature_chain_succ (a : Fin (n + 2) → ℤ) (h : IsChainRegular a) :
    ((chain a).map (Int.cast : ℤ → ℝ)).signature =
      Int.sign (chainState a 0 0 * chainState (Fin.tail a) 0 0) +
        ((chain (Fin.tail a)).map (Int.cast : ℤ → ℝ)).signature := by
  obtain ⟨U, e, hU, he⟩ := exists_chain_blocks a h
  set B := (chain a).map (Int.cast : ℤ → ℝ) with hB
  have hsym : B.IsHermitian := by
    ext i j
    simp [hB, (chain_isSymm a).apply i j]
  have hu : IsUnit U.det := by rw [hU]; exact isUnit_one
  set c := (chainState a 0 0 : ℝ) / chainState (Fin.tail a) 0 0 with hc
  have hone : (Matrix.of fun _ _ : Fin 1 => c) = Matrix.diagonal fun _ => c := by
    ext i j
    simp [Subsingleton.elim i j]
  rw [signature, signature, ← hsym.posInertia_congr U hu, ← hsym.negInertia_congr U hu,
    ← posInertia_submatrix_equiv e, ← negInertia_submatrix_equiv e, he,
    posInertia_fromBlocks_zero, negInertia_fromBlocks_zero, hone, posInertia_diagonal,
    negInertia_diagonal]
  have hmul : (chainState a 0 0 : ℝ) * chainState (Fin.tail a) 0 0 =
      ((chainState a 0 0 * chainState (Fin.tail a) 0 0 : ℤ) : ℝ) := by push_cast; rfl
  have hP : (chainState (Fin.tail a) 0 0 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h.2.1
  have hc' : c = (chainState a 0 0 : ℝ) * chainState (Fin.tail a) 0 0 /
      ((chainState (Fin.tail a) 0 0 : ℝ) ^ 2) := by
    rw [hc]
    field_simp
  rcases lt_or_gt_of_ne (mul_ne_zero h.1 h.2.1) with hs | hs
  · have hlt : c < 0 := by
      rw [hc', hmul]
      exact div_neg_of_neg_of_pos (Int.cast_lt_zero.2 hs) (by positivity)
    rw [Int.sign_eq_neg_one_of_neg hs]
    simp [hlt, hlt.not_gt]
    ring
  · have hlt : 0 < c := by
      rw [hc', hmul]
      exact div_pos (Int.cast_pos.2 hs) (by positivity)
    rw [Int.sign_eq_one_of_pos hs]
    simp [hlt, hlt.not_gt]
    ring

/-- The determinant of a regular chain. -/
theorem det_chain (a : Fin n → ℤ) (h : IsChainRegular a) : (chain a).det = chainState a 0 0 := by
  have hd := det_chain_map a h
  rw [show (chain a).map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix (chain a) from rfl,
    ← RingHom.map_det] at hd
  exact Int.cast_injective hd

/-- The real matrix of a regular chain is invertible. -/
theorem isUnit_det_chain_map (a : Fin (n + 1) → ℤ) (h : IsChainRegular a) :
    IsUnit ((chain a).map (Int.cast : ℤ → ℝ)).det := by
  rw [det_chain_map a h]
  exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 h.1)

/-- The corners of the inverse of the matrix of a regular chain. -/
theorem chain_inv_apply (a : Fin (n + 1) → ℤ) (h : IsChainRegular a) :
    let B := ((chain a).map (Int.cast : ℤ → ℝ))⁻¹
    B 0 0 = chainState a 1 0 / chainState a 0 0 ∧
      B (Fin.last n) (Fin.last n) = chainState a 0 1 / chainState a 0 0 ∧
      B (Fin.last n) 0 = (-1) ^ n / (chainState a 0 0 : ℝ) ∧
      B 0 (Fin.last n) = (-1) ^ n / (chainState a 0 0 : ℝ) := by
  obtain ⟨x, y, hx, hy, hx0, hyl, hxl, hy0⟩ := exists_chain_solutions a h
  have hu := isUnit_det_chain_map a h
  have hcol : ∀ (v : Fin (n + 1) → ℝ) j, (chain a).map (Int.cast : ℤ → ℝ) *ᵥ v = Pi.single j 1 →
      ∀ i, ((chain a).map (Int.cast : ℤ → ℝ))⁻¹ i j = v i := fun v j hv i => by
    have e := congrArg (fun w => ((chain a).map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ w) hv
    simp only [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, mulVec_single_one] at e
    rw [e]
    rfl
  exact ⟨(hcol x 0 hx 0).trans hx0, (hcol y _ hy _).trans hyl, (hcol x 0 hx _).trans hxl,
    (hcol y _ hy 0).trans hy0⟩

/-- **The Dedekind sum of a chain.** The sum of the entries, plus the first and the last
diagonal entry of the inverse, minus three signatures, is twelve times a Dedekind sum. -/
theorem chain_dedekind : ∀ {n : ℕ} (a : Fin n → ℤ), IsChainRegular a →
    (∑ i, (a i : ℚ)) + ((chainState a 1 0 : ℚ) + chainState a 0 1) / chainState a 0 0
        - 3 * (((chain a).map (Int.cast : ℤ → ℝ)).signature : ℚ) =
      12 * dedekindSum (Int.sign (chainState a 0 0) * chainState a 1 0) (chainState a 0 0).natAbs
  | 0, a, _ => by
    have hs : ((chain a).map (Int.cast : ℤ → ℝ)).signature = 0 := by
      simp [signature, posInertia, negInertia]
    simp [hs, chainState, dedekindSum]
  | n + 1, a, h => by
    set P := chainState (Fin.tail a) 0 0 with hP
    set Q := chainState (Fin.tail a) 1 0 with hQ
    set R := chainState (Fin.tail a) 0 1 with hR
    set S := chainState (Fin.tail a) 1 1 with hS
    have ih := chain_dedekind (Fin.tail a) h.2
    have h00 : chainState a 0 0 = a 0 * P - Q := chainState_zero_apply a 0
    have h01 : chainState a 0 1 = a 0 * R - S := chainState_zero_apply a 1
    have h10 : chainState a 1 0 = P := chainState_one_apply a 0
    have hdet : P * S - Q * R = -1 := chainState_det (Fin.tail a)
    have hP0 : P ≠ 0 := by
      cases n with
      | zero => simp [hP, chainState]
      | succ n => exact h.2.1
    have hsig : ((chain a).map (Int.cast : ℤ → ℝ)).signature =
        Int.sign (chainState a 0 0 * P) +
          ((chain (Fin.tail a)).map (Int.cast : ℤ → ℝ)).signature := by
      cases n with
      | zero =>
        have hP1 : P = 1 := by simp [hP, chainState]
        have hQ0 : Q = 0 := by simp [hQ, chainState]
        have hm : (chain a).map (Int.cast : ℤ → ℝ) = Matrix.diagonal fun _ => (a 0 : ℝ) := by
          ext i j
          fin_cases i; fin_cases j
          simp [chain_zero_zero]
        have ha : a 0 ≠ 0 := by
          intro h0
          exact h.1 (by rw [h00, h0, hQ0, zero_mul, sub_zero])
        have hz : ((chain (Fin.tail a)).map (Int.cast : ℤ → ℝ)).signature = 0 := by
          simp [signature, posInertia, negInertia]
        rw [hm, hz, add_zero, h00, hP1, hQ0, mul_one, mul_one, sub_zero]
        rcases lt_or_gt_of_ne ha with hs | hs
        · rw [Int.sign_eq_neg_one_of_neg hs]
          simp [signature, posInertia_diagonal, negInertia_diagonal, hs, hs.not_gt]
        · rw [Int.sign_eq_one_of_pos hs]
          simp [signature, posInertia_diagonal, negInertia_diagonal, hs, hs.not_gt]
      | succ n => exact signature_chain_succ a h
    set P' := chainState a 0 0 with hP'
    have hcop : IsCoprime P' P := ⟨-R, a 0 * R - S, by rw [h00]; linear_combination -hdet⟩
    have hrec := dedekindSum_sign_reciprocity h.1 hP0 hcop
    have hflip : dedekindSum (Int.sign P * P') P.natAbs =
        -dedekindSum (Int.sign P * Q) P.natAbs := by
      rw [← dedekindSum_neg, h00, show Int.sign P * (a 0 * P - Q) =
        -(Int.sign P * Q) + a 0 * (P.natAbs : ℤ) from by
          rw [Int.natCast_natAbs, ← Int.sign_mul_self_eq_abs]; ring, dedekindSum_add_intCast_mul]
    rw [hflip] at hrec
    rw [Fin.sum_univ_succ, h10, h01, hsig]
    have htail : (∑ i, ((Fin.tail a i : ℤ) : ℚ)) = ∑ i : Fin n, (a i.succ : ℚ) := rfl
    rw [htail] at ih
    have hP'q : (P' : ℚ) ≠ 0 := Int.cast_ne_zero.2 h.1
    have hPq : (P : ℚ) ≠ 0 := Int.cast_ne_zero.2 hP0
    have e00 : (P' : ℚ) = a 0 * P - Q := by exact_mod_cast h00
    have hdq : (P : ℚ) * S - Q * R = -1 := by exact_mod_cast hdet
    have key : (a 0 : ℚ) + ((P : ℚ) + (a 0 * R - S)) / P' - ((Q : ℚ) + R) / P =
        (P' : ℚ) / P + (P : ℚ) / P' + 1 / ((P' : ℚ) * P) := by
      field_simp
      linear_combination (-(R : ℚ) - P') * e00 - hdq
    push_cast
    linear_combination key + ih + (1 : ℚ) * hrec.symm

/-- Every fraction is, up to a common sign of its terms, the continued fraction of a regular
chain. -/
theorem exists_chain_fraction (p q : ℤ) (hq : q ≠ 0) (hp : p ≠ 0) (hpq : IsCoprime p q) :
    ∃ (l : ℕ) (a : Fin (l + 1) → ℤ), IsChainRegular a ∧
      (chainState a 0 0 = p ∧ chainState a 1 0 = q ∨
        chainState a 0 0 = -p ∧ chainState a 1 0 = -q) := by
  induction hN : q.natAbs using Nat.strong_induction_on generalizing p q with
  | _ N ih =>
    by_cases h1 : q.natAbs = 1
    · refine ⟨0, fun _ => p * q, ⟨by simp [chainState, hp, hq], trivial⟩, ?_⟩
      rcases Int.natAbs_eq_iff.1 h1 with rfl | rfl <;> simp [chainState]
    · set r := p / q * q - p with hr
      have hrq : r = -(p % q) := by rw [hr, Int.emod_def]; ring
      have hr0 : r ≠ 0 := by
        intro h0
        refine h1 (Int.isUnit_iff_natAbs_eq.1 (hpq.isUnit_of_dvd' ?_ dvd_rfl))
        exact ⟨p / q, by linarith [hr ▸ h0]⟩
      have hlt : r.natAbs < q.natAbs := by
        rw [hrq, Int.natAbs_neg]
        have h2 := Int.emod_nonneg p hq
        have h3 := Int.emod_lt_abs p hq
        have h4 : |q| = q.natAbs := (Int.natCast_natAbs q).symm
        omega
      have hcop : IsCoprime q r := by
        rw [hr, show p / q * q - p = -p + q * (p / q) from by ring]
        exact (hpq.symm.neg_right).add_mul_left_right _
      obtain ⟨l, a, ha, hs⟩ := ih r.natAbs (hN ▸ hlt) q r hr0 hq hcop rfl
      have h00 : chainState (Fin.cons (p / q) a : Fin (l + 2) → ℤ) 0 0 =
          p / q * chainState a 0 0 - chainState a 1 0 := by
        rw [chainState_zero_apply, Fin.cons_zero, Fin.tail_cons]
      have h10 : chainState (Fin.cons (p / q) a : Fin (l + 2) → ℤ) 1 0 = chainState a 0 0 := by
        rw [chainState_one_apply, Fin.tail_cons]
      refine ⟨l + 1, Fin.cons (p / q) a, ⟨?_, by rw [Fin.tail_cons]; exact ha⟩, ?_⟩
      · rw [h00]
        rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> intro hz <;> exact hp (by linarith)
      · rw [h00, h10]
        rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inl ⟨by rw [e1, e2, hr]; ring, e1⟩
        · exact Or.inr ⟨by rw [e1, e2, hr]; ring, e1⟩

end Matrix
