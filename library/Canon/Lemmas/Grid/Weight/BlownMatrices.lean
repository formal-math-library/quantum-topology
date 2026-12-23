/-
Three determinants met in the matrix of winding powers of a blown grid.
-/
import Mathlib.Algebra.Field.GeomSum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Matrices of a blown grid

Inside a block the powers of `u` minus their interpolations between the ends form one matrix of
known determinant; the blocks of lines are chained along the companion, and in the first block
the chain closes with a matrix whose determinant is `1 + u + ⋯ + u ^ m`.

## Main results

* `Matrix.det_interpolationDefect`, `Matrix.det_shiftCorner`, `Matrix.det_chainedBlocks`.
-/

open Finset

namespace Matrix

variable {K : Type*} [Field K]

/-- The upper triangular matrix of ones has determinant one. -/
private theorem det_upperOnes (m : ℕ) :
    (of fun a i : Fin m => if a ≤ i then (1 : K) else 0).det = 1 := by
  rw [det_of_isUpperTriangular fun a i hai => by simp [not_le.2 (show i < a from hai)]]
  simp

/-- A sum over the indices up to a given one. -/
private theorem sum_ite_le_eq {m : ℕ} (f : ℕ → K) (a : Fin m) :
    ∑ i : Fin m, (if i ≤ a then f i else 0) = ∑ i ∈ range ((a : ℕ) + 1), f i := by
  simp only [Fin.le_def]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ (a : ℕ) then f i else 0) m, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp
  omega

/-- **The defect of the interpolation.** -/
theorem det_interpolationDefect (u : K) (m : ℕ) (hu : u ^ (m + 1) ≠ 1) :
    ∃ e : ℕ, (of fun a j : Fin m => u ^ (min (a : ℕ) j + 1) - 1 -
        (u ^ ((j : ℕ) + 1) - 1) / (u ^ (m + 1) - 1) * (u ^ ((a : ℕ) + 1) - 1)).det *
      (u ^ (m + 1) - 1) = (u - 1) ^ (m + 1) * u ^ e := by
  classical
  set Q : K := u ^ (m + 1) - 1 with hQ
  have hQ0 : Q ≠ 0 := sub_ne_zero.2 hu
  set d : Fin m → K := fun i => (u - 1) * u ^ (i : ℕ)
  have hd : ∀ a : Fin m, ∑ i, (if i ≤ a then d i else 0) = u ^ ((a : ℕ) + 1) - 1 := fun a => by
    rw [sum_ite_le_eq (fun i => (u - 1) * u ^ i) a, ← mul_sum, mul_geom_sum]
  set U : Matrix (Fin m) (Fin m) K := of fun a i => if a ≤ i then (1 : K) else 0
  set M : Matrix (Fin m) (Fin m) K :=
    1 + replicateCol Unit (fun _ : Fin m => -Q⁻¹) * replicateRow Unit d
  have hprod : (of fun a j : Fin m => u ^ (min (a : ℕ) j + 1) - 1 -
      (u ^ ((j : ℕ) + 1) - 1) / Q * (u ^ ((a : ℕ) + 1) - 1)) =
      U.transpose * diagonal d * M * U := by
    ext a j
    simp only [Matrix.mul_assoc, M, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, add_apply]
    rw [← Matrix.mul_assoc (U.transpose), ← Matrix.mul_assoc (U.transpose)]
    have h1 : (U.transpose * diagonal d * U) a j = u ^ (min (a : ℕ) j + 1) - 1 := by
      have := hd (min a j)
      rw [Fin.coe_min] at this
      rw [← this, Matrix.mul_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_diagonal]
      simp only [U, transpose_apply, of_apply, le_min_iff]
      split_ifs <;> simp_all
    have h2 : (U.transpose * diagonal d *
        (replicateCol Unit (fun _ : Fin m => -Q⁻¹) * (replicateRow Unit d * U))) a j =
        -((u ^ ((j : ℕ) + 1) - 1) / Q * (u ^ ((a : ℕ) + 1) - 1)) := by
      rw [← Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_unique]
      have e1 : (U.transpose * diagonal d * replicateCol Unit fun _ : Fin m => -Q⁻¹) a default =
          (u ^ ((a : ℕ) + 1) - 1) * -Q⁻¹ := by
        rw [← hd a, sum_mul, Matrix.mul_apply]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_diagonal]
        simp only [U, transpose_apply, of_apply, replicateCol_apply]
        split_ifs <;> ring
      have e2 : (replicateRow Unit d * U) default j = u ^ ((j : ℕ) + 1) - 1 := by
        rw [← hd j, Matrix.mul_apply]
        refine sum_congr rfl fun i _ => ?_
        simp only [U, of_apply, replicateRow_apply]
        split_ifs <;> simp
      rw [e1, e2]
      ring
    rw [h1, h2, of_apply]
    ring
  have hM : M.det * Q = (u - 1) * u ^ m := by
    rw [det_one_add_replicateCol_mul_replicateRow, dotProduct, add_mul, one_mul, sum_mul]
    have hs : ∑ i : Fin m, d i = u ^ m - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (u - 1) * u ^ i) m, ← mul_sum, mul_geom_sum]
    rw [sum_congr rfl fun i _ => show d i * -Q⁻¹ * Q = -d i by field_simp, sum_neg_distrib, hs,
      hQ]
    ring
  refine ⟨(∑ i : Fin m, (i : ℕ)) + m, ?_⟩
  rw [hprod, det_mul, det_mul, det_mul, det_transpose, det_diagonal, det_upperOnes, one_mul,
    mul_one, mul_assoc, hM, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_pow_eq_pow_sum, pow_succ, pow_add]
  ring

/-- **The corner of the chain.** -/
theorem det_shiftCorner (u : K) (m : ℕ) :
    (of fun a p : Fin m => (if p = a then (1 : K) else 0) +
        (if (p : ℕ) = 0 then u ^ ((a : ℕ) + 1) else 0) -
        if (p : ℕ) = (a : ℕ) + 1 then 1 else 0).det = ∑ i ∈ range (m + 1), u ^ i := by
  classical
  rcases m with _ | k
  · simp
  set B : Matrix (Fin (k + 1)) (Fin (k + 1)) K := of fun a p =>
    (if p = a then (1 : K) else 0) - if (p : ℕ) = (a : ℕ) + 1 then 1 else 0
  set t : Fin (k + 1) → K := fun a => ∑ i : Fin (k + 1), if a ≤ i then u ^ ((i : ℕ) + 1) else 0
  have hB : B.det = 1 := by
    rw [det_of_isUpperTriangular fun a p hap => by
      have h1 : (p : ℕ) < a := hap
      simp [B, Fin.ext_iff, show (p : ℕ) ≠ a by omega, show (p : ℕ) ≠ (a : ℕ) + 1 by omega]]
    simp [B]
  have ht : ∀ a, (B *ᵥ t) a = u ^ ((a : ℕ) + 1) := by
    intro a
    simp only [mulVec, dotProduct, B, of_apply, sub_mul, ite_mul, one_mul, zero_mul,
      sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    by_cases ha : (a : ℕ) + 1 < k + 1
    · rw [sum_eq_single ⟨(a : ℕ) + 1, ha⟩ (fun p _ hp => if_neg fun e => hp (Fin.ext e))
        (fun h => absurd (mem_univ _) h), if_pos rfl, ← sum_sub_distrib,
        sum_eq_single a (fun i _ hi => ?_) (fun h => absurd (mem_univ _) h)]
      · simp [Fin.le_def]
      · simp only [Fin.le_def]
        have := Fin.val_ne_of_ne hi
        split_ifs <;> simp <;> omega
    · rw [sum_eq_zero fun p _ => if_neg (by omega), sub_zero]
      simp only [t]
      rw [sum_eq_single a
        (fun i _ hi => if_neg fun e => hi (le_antisymm (Fin.le_def.2 (by omega)) e))
        (fun h => absurd (mem_univ _) h), if_pos le_rfl]
  have hmat : (of fun a p : Fin (k + 1) => (if p = a then (1 : K) else 0) +
      (if (p : ℕ) = 0 then u ^ ((a : ℕ) + 1) else 0) -
        if (p : ℕ) = (a : ℕ) + 1 then 1 else 0) =
      B * (1 + replicateCol Unit t * replicateRow Unit (Pi.single 0 (1 : K))) := by
    ext a p
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← replicateCol_mulVec]
    simp only [add_apply, Matrix.mul_apply, replicateCol_apply, replicateRow_apply,
      Fintype.sum_unique, ht]
    simp only [Pi.single_apply, Fin.ext_iff, B, of_apply, Fin.val_zero]
    split_ifs <;> ring
  rw [hmat, det_mul, hB, one_mul, det_one_add_replicateCol_mul_replicateRow, single_dotProduct,
    one_mul, sum_range_succ' (fun i => u ^ i), pow_zero, add_comm, ← Fin.sum_univ_eq_sum_range
      (fun i => u ^ (i + 1))]
  simp [t]

/-- **Blocks chained in a cycle.**  The block `j` is tied to the next by the multipliers `r`, and
the last to the first by a corner; with weights `z` that solve the ties the determinant is that
of the corner, up to a factor made of the multipliers. -/
theorem det_chainedBlocks {l m : ℕ} (S : Submonoid K) (hneg : (-1 : K) ∈ S)
    (hinv : ∀ x ∈ S, x⁻¹ ∈ S) (h0 : (0 : K) ∉ S) (κ : Fin (l + 1) → Fin m → K)
    (r r' z : Fin (l + 1) → K) (c d : K) (A : Matrix (Fin m) (Fin m) K)
    (hκ : ∀ j a, κ j a ∈ S) (hr : ∀ j, r j ∈ S) (hz : ∀ j, z j ∈ S) (hd : d ∈ S)
    (hz0 : z 0 = 1) (hrec : ∀ j : Fin l, r j.castSucc * z j.castSucc = r' j.castSucc * z j.succ)
    (hlast : c * z (Fin.last l) = d) :
    ∃ s ∈ S, (of fun x y : Fin (l + 1) × Fin m =>
        if x.1 = Fin.last l then
          (if y.1 = Fin.last l then (if y.2 = x.2 then c else 0) else 0) +
            if y.1 = 0 then d * A x.2 y.2 else 0
        else if y.2 = x.2 then κ x.1 x.2 * ((if y.1 = x.1 then r x.1 else 0) -
          if y.1 = x.1 + 1 then r' x.1 else 0) else 0).det =
      s * (1 + A).det := by
  classical
  set Φ : Matrix (Fin (l + 1) × Fin m) (Fin (l + 1) × Fin m) K := of fun x y =>
    if x.1 = Fin.last l then
      (if y.1 = Fin.last l then (if y.2 = x.2 then c else 0) else 0) +
        if y.1 = 0 then d * A x.2 y.2 else 0
    else if y.2 = x.2 then κ x.1 x.2 * ((if y.1 = x.1 then r x.1 else 0) -
      if y.1 = x.1 + 1 then r' x.1 else 0) else 0
  set Z : Matrix (Fin (l + 1)) (Fin (l + 1)) K := of fun i j => if j ≤ i then z i else 0
  set Z' : Matrix (Fin (l + 1) × Fin m) (Fin (l + 1) × Fin m) K :=
    kroneckerMap (· * ·) Z (1 : Matrix (Fin m) (Fin m) K)
  have hZ : Z'.det = (∏ i, z i) ^ m := by
    rw [det_kronecker, det_one, one_pow, mul_one, Fintype.card_fin,
      det_of_isLowerTriangular Z fun i j hij => by
        simp [Z, not_le.2 (show i < j from hij)]]
    simp [Z]
  have happ : ∀ x y, (Φ * Z') x y =
      if x.1 = Fin.last l then
        (if y.2 = x.2 then c * z (Fin.last l) else 0) + if y.1 = 0 then d * A x.2 y.2 else 0
      else if y.2 = x.2 ∧ y.1 = x.1 + 1 then -(κ x.1 x.2 * (r x.1 * z x.1)) else 0 := by
    rintro ⟨i, a⟩ ⟨j, p⟩
    have hZ' : ∀ (w : Fin (l + 1)) (q : Fin m),
        Z' (w, q) (j, p) = if q = p then Z w j else 0 := fun w q => by
      simp [Z', one_apply]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hZ', mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, Φ, of_apply]
    by_cases hi : i = Fin.last l
    · rw [if_pos hi]
      simp only [if_pos hi, add_mul, sum_add_distrib]
      congr 1
      · rw [sum_eq_single (Fin.last l) (fun w _ hw => by rw [if_neg hw, zero_mul])
          fun h => absurd (mem_univ _) h, if_pos rfl, ite_mul, zero_mul]
        simp [Z, Fin.le_last]
      · rw [sum_eq_single 0 (fun w _ hw => by rw [if_neg hw, zero_mul])
          fun h => absurd (mem_univ _) h, if_pos rfl]
        by_cases hj : j = 0
        · subst hj
          simp [Z, hz0]
        · simp [Z, hj]
    · simp only [if_neg hi]
      by_cases hp : p = a
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
        subst hp
        simp only [↓reduceIte, true_and, mul_sub, sub_mul, sum_sub_distrib]
        rw [sum_eq_single i.castSucc (fun w _ hw => by rw [if_neg hw, mul_zero, zero_mul])
            fun h => absurd (mem_univ _) h, if_pos rfl,
          sum_eq_single i.succ (fun w _ hw => by
            rw [Fin.coeSucc_eq_succ, if_neg hw, mul_zero, zero_mul])
            fun h => absurd (mem_univ _) h, Fin.coeSucc_eq_succ, if_pos rfl]
        have hr' := hrec i
        have hiff : j ≤ i.succ ↔ j ≤ i.castSucc ∨ j = i.succ := by
          simp only [Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
          omega
        simp only [Z, of_apply]
        by_cases h1 : j ≤ i.castSucc
        · have h2 : j ≠ i.succ := fun e => by
            rw [e, Fin.le_def] at h1
            simp at h1
          rw [if_pos h1, if_pos (hiff.2 (Or.inl h1)), if_neg h2]
          linear_combination κ i.castSucc p * hr'
        · by_cases h2 : j = i.succ
          · rw [if_neg h1, if_pos (hiff.2 (Or.inr h2)), if_pos h2]
            linear_combination κ i.castSucc p * hr'
          · rw [if_neg h1, if_neg (fun e => (hiff.1 e).elim h1 h2), if_neg h2]
            ring
      · simp [hp]
  -- the rows of a block are read at the next one
  set e : Equiv.Perm (Fin (l + 1) × Fin m) := Equiv.prodCongr (Equiv.subRight 1) (Equiv.refl _)
  set N := (Φ * Z').submatrix e id with hN
  have hNapp : ∀ x y, N x y =
      if x.1 = 0 then (if y.2 = x.2 then c * z (Fin.last l) else 0) +
          if y.1 = 0 then d * A x.2 y.2 else 0
      else if y.2 = x.2 ∧ y.1 = x.1 then -(κ (x.1 - 1) x.2 * (r (x.1 - 1) * z (x.1 - 1)))
      else 0 := by
    intro x y
    rw [hN, submatrix_apply, happ]
    have h1 : x.1 - 1 = Fin.last l ↔ x.1 = 0 := by
      rw [sub_eq_iff_eq_add]
      simp
    simp only [e, id, Equiv.prodCongr_apply, Prod.map, Equiv.subRight_apply, Equiv.refl_apply, h1,
      sub_add_cancel]
  have hblock : N.BlockTriangular Prod.fst := by
    intro x y hxy
    rw [hNapp, if_neg (fun e => by
      rw [e] at hxy
      exact Fin.not_lt_zero _ hxy), if_neg fun e => hxy.ne e.2]
  have hdet : N.det = d ^ m * (1 + A).det *
      ∏ j ∈ univ.erase (0 : Fin (l + 1)), ∏ a, -(κ (j - 1) a * (r (j - 1) * z (j - 1))) := by
    set ι : ∀ j : Fin (l + 1), Fin m ≃ {x : Fin (l + 1) × Fin m // x.1 = j} := fun j =>
      ⟨fun a => ⟨(j, a), rfl⟩, fun x => x.1.2, fun a => rfl,
        fun x => Subtype.ext (Prod.ext x.2.symm rfl)⟩
    have hsub : ∀ j, (N.toSquareBlock Prod.fst j).det =
        (N.submatrix (fun a => (j, a)) fun a => (j, a)).det := fun j => by
      rw [← det_submatrix_equiv_self (ι j)]
      rfl
    rw [hblock.det_fintype, ← mul_prod_erase univ _ (mem_univ 0)]
    congr 1
    · rw [hsub, show (N.submatrix (fun a => ((0 : Fin (l + 1)), a)) fun a => (0, a)) =
          d • (1 + A) from ext fun a p => ?_, det_smul, Fintype.card_fin]
      simp only [submatrix_apply, hNapp, if_true, hlast, smul_apply, add_apply, one_apply,
        smul_eq_mul]
      by_cases hpa : p = a
      · subst hpa
        simp [mul_add]
      · simp [hpa, Ne.symm hpa]
    · refine prod_congr rfl fun j hj => ?_
      rw [hsub, show (N.submatrix (fun a => (j, a)) fun a => (j, a)) = diagonal (fun a =>
          -(κ (j - 1) a * (r (j - 1) * z (j - 1)))) from ext fun a p => ?_, det_diagonal]
      simp only [submatrix_apply, hNapp, if_neg (mem_erase.1 hj).1, and_true, diagonal_apply]
      by_cases hpa : p = a
      · subst hpa
        simp
      · simp [hpa, Ne.symm hpa]
  have hzp : (∏ i, z i) ^ m ∈ S := pow_mem (prod_mem fun i _ => hz i) _
  have hne : (∏ i, z i) ^ m ≠ 0 := fun h => h0 (h ▸ hzp)
  refine ⟨(((Equiv.Perm.sign e : ℤˣ) : ℤ) : K) * (d ^ m *
    ∏ j ∈ univ.erase (0 : Fin (l + 1)), ∏ a, -(κ (j - 1) a * (r (j - 1) * z (j - 1)))) *
      ((∏ i, z i) ^ m)⁻¹, ?_, ?_⟩
  · refine mul_mem (mul_mem ?_
      (mul_mem (pow_mem hd _) (prod_mem fun j _ => prod_mem fun a _ => ?_)))
      (hinv _ hzp)
    · rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> rw [h] <;> simp [hneg]
    · rw [neg_eq_neg_one_mul]
      exact mul_mem hneg (mul_mem (hκ _ _) (mul_mem (hr _) (hz _)))
  · have h := det_permute e (Φ * Z')
    rw [← hN, hdet, det_mul, hZ] at h
    have hs : ((((Equiv.Perm.sign e : ℤˣ) : ℤ) : K)) * (((Equiv.Perm.sign e : ℤˣ) : ℤ) : K) =
        1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    show Φ.det = _
    generalize (∏ j ∈ univ.erase (0 : Fin (l + 1)), ∏ a,
      -(κ (j - 1) a * (r (j - 1) * z (j - 1)))) = P at h ⊢
    field_simp
    linear_combination -(((Equiv.Perm.sign e : ℤˣ) : ℤ) : K) * h - (Φ.det * (∏ i, z i) ^ m) * hs

end Matrix
