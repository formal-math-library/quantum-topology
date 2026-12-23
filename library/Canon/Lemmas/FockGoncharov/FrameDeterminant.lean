/-
Determinants of lists of vectors, and the minors of frames of flags as such determinants.
-/
import Canon.Lemmas.FockGoncharov.FlagMinor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Determinants of lists of vectors

The minor `Δ_{a,b,c}` of three frames is the determinant of the list of the first `a`, `b` and `c`
vectors of the frames.  Written on lists, the exchange of two blocks, the change of one frame and
the three-term relation of Plücker are statements about concatenations.

## Main statements

* `FockGoncharov.rowsDet_append_comm`: the exchange of two blocks.
* `FockGoncharov.rowsDet_plucker`: the three-term relation.
* `FockGoncharov.wedgeMinor_three`, `FockGoncharov.wedgeMinor_four`: minors as such determinants.
-/

open Matrix
open scoped MatrixGroups

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ}

/-- The matrix whose rows are the first `m` members of a list, completed by zero rows. -/
def rowsMatrix (l : List (Fin m → K)) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i => l.getD i 0

/-- The determinant of the first `m` members of a list. -/
def rowsDet (l : List (Fin m → K)) : K :=
  (rowsMatrix l).det

/-- The column `r` of a matrix, zero beyond the last one. -/
def colVec (g : Matrix (Fin m) (Fin m) K) (r : ℕ) : Fin m → K :=
  if h : r < m then gᵀ ⟨r, h⟩ else 0

/-- The first `a` columns of a matrix. -/
def prefixCols (g : Matrix (Fin m) (Fin m) K) (a : ℕ) : List (Fin m → K) :=
  (List.range a).map (colVec g)

@[simp]
theorem length_prefixCols (g : Matrix (Fin m) (Fin m) K) (a : ℕ) :
    (prefixCols g a).length = a := by
  simp [prefixCols]

@[simp]
theorem prefixCols_zero (g : Matrix (Fin m) (Fin m) K) : prefixCols g 0 = [] := rfl

theorem prefixCols_succ (g : Matrix (Fin m) (Fin m) K) (a : ℕ) :
    prefixCols g (a + 1) = prefixCols g a ++ [colVec g a] := by
  simp [prefixCols, List.range_succ]

theorem colVec_mem_prefixCols (g : Matrix (Fin m) (Fin m) K) {r a : ℕ} (h : r < a) :
    colVec g r ∈ prefixCols g a :=
  List.mem_map.2 ⟨r, List.mem_range.2 h, rfl⟩

theorem prefixCols_getD (g : Matrix (Fin m) (Fin m) K) {r a : ℕ} (h : r < a) :
    (prefixCols g a).getD r 0 = colVec g r := by
  simp [prefixCols, List.getD_eq_getElem?_getD, h]

/-! ### The determinant as a function of one vector -/

/-- A row of a list is replaced by updating the row of the matrix. -/
theorem rowsMatrix_append_cons (l r : List (Fin m → K)) (u : Fin m → K) (hl : l.length < m) :
    rowsMatrix (l ++ u :: r) = (rowsMatrix (l ++ 0 :: r)).updateRow ⟨l.length, hl⟩ u := by
  ext i j
  by_cases hi : i = ⟨l.length, hl⟩
  · subst hi
    simp [rowsMatrix, List.getD_eq_getElem?_getD]
  · have hne : (i : ℕ) ≠ l.length := fun h => hi (Fin.ext h)
    rw [Matrix.updateRow_ne hi]
    simp only [rowsMatrix, Matrix.of_apply]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    · obtain ⟨d, hd⟩ : ∃ d, (i : ℕ) = l.length + (d + 1) := ⟨i - l.length - 1, by omega⟩
      simp [List.getD_eq_getElem?_getD, hd, List.getElem?_append_right]

/-- The determinant as a linear function of the vector between two lists. -/
noncomputable def rowsDetLinear (l r : List (Fin m → K)) (hl : l.length < m) :
    (Fin m → K) →ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin m → K) [⋀^Fin m]→ₗ[K] K).toMultilinearMap.toLinearMap
    (rowsMatrix (l ++ 0 :: r)) ⟨l.length, hl⟩

theorem rowsDetLinear_apply (l r : List (Fin m → K)) (hl : l.length < m) (u : Fin m → K) :
    rowsDetLinear l r hl u = rowsDet (l ++ u :: r) := by
  rw [rowsDet, rowsMatrix_append_cons l r u hl]
  rfl

/-- A vector that occurs in the list before it makes the determinant zero. -/
theorem rowsDet_eq_zero_of_mem (l r : List (Fin m → K)) {u : Fin m → K} (hu : u ∈ l)
    (hl : l.length < m) : rowsDet (l ++ u :: r) = 0 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  refine Matrix.det_zero_of_row_eq (i := (⟨i, hi.trans hl⟩ : Fin m)) (j := ⟨l.length, hl⟩)
    (fun h => hi.ne (congrArg Fin.val h)) (funext fun c => ?_)
  simp [rowsMatrix, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    List.getElem?_eq_getElem hi]

/-- Two neighbouring vectors are exchanged with a sign. -/
theorem rowsDet_swap (l r : List (Fin m → K)) (u v : Fin m → K) (hl : l.length + 1 < m) :
    rowsDet (l ++ u :: v :: r) = -rowsDet (l ++ v :: u :: r) := by
  have hl' : l.length < m := by omega
  have h2 : ∀ x : Fin m → K, (l ++ [x]).length < m := fun x => by simpa using hl
  have diag : ∀ x : Fin m → K, rowsDet (l ++ x :: x :: r) = 0 := fun x => by
    simpa using rowsDet_eq_zero_of_mem (l ++ [x]) r (u := x) (by simp) (h2 x)
  have right : ∀ x y z : Fin m → K, rowsDet (l ++ x :: (y + z) :: r) =
      rowsDet (l ++ x :: y :: r) + rowsDet (l ++ x :: z :: r) := fun x y z => by
    have := map_add (rowsDetLinear (l ++ [x]) r (h2 x)) y z
    simpa [rowsDetLinear_apply] using this
  have left : ∀ x y z : Fin m → K, rowsDet (l ++ (x + y) :: z :: r) =
      rowsDet (l ++ x :: z :: r) + rowsDet (l ++ y :: z :: r) := fun x y z => by
    have := map_add (rowsDetLinear l (z :: r) hl') x y
    simpa [rowsDetLinear_apply] using this
  have h := diag (u + v)
  rw [left, right, right, diag, diag, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- A vector is moved past a block with the sign of the length of the block. -/
theorem rowsDet_move (l l' r : List (Fin m → K)) (u : Fin m → K)
    (hl : l.length + l'.length < m) :
    rowsDet (l ++ u :: (l' ++ r)) = (-1) ^ l'.length * rowsDet (l ++ (l' ++ u :: r)) := by
  induction l' generalizing l with
  | nil => simp
  | cons v l' ih =>
    simp only [List.length_cons] at hl ⊢
    rw [List.cons_append, rowsDet_swap l _ u v (by omega),
      show l ++ v :: u :: (l' ++ r) = (l ++ [v]) ++ u :: (l' ++ r) by simp,
      ih (l ++ [v]) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    simp [pow_succ]

/-- Two neighbouring blocks are exchanged with the sign of the product of their lengths. -/
theorem rowsDet_append_comm (l x y r : List (Fin m → K))
    (hl : l.length + x.length + y.length ≤ m) :
    rowsDet (l ++ (x ++ (y ++ r))) =
      (-1) ^ (x.length * y.length) * rowsDet (l ++ (y ++ (x ++ r))) := by
  induction x generalizing l with
  | nil => simp
  | cons a x ih =>
    simp only [List.length_cons] at hl ⊢
    rw [List.cons_append, show l ++ a :: (x ++ (y ++ r)) = (l ++ [a]) ++ (x ++ (y ++ r)) by simp,
      ih (l ++ [a]) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
      show (l ++ [a]) ++ (y ++ (x ++ r)) = l ++ a :: (y ++ (x ++ r)) by simp,
      rowsDet_move l y (x ++ r) a (by omega)]
    rw [show (x.length + 1) * y.length = x.length * y.length + y.length by ring, pow_add, mul_assoc,
      List.cons_append]

/-- A change of coordinates multiplies the determinant by its determinant. -/
theorem rowsDet_map_mulVec (A : Matrix (Fin m) (Fin m) K) (l : List (Fin m → K)) :
    rowsDet (l.map (A *ᵥ ·)) = A.det * rowsDet l := by
  have h : rowsMatrix (l.map (A *ᵥ ·)) = rowsMatrix l * Aᵀ := by
    ext i j
    simp only [rowsMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[(i : ℕ)]? with
    | none => simp
    | some w => simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [rowsDet, h, Matrix.det_mul, Matrix.det_transpose, rowsDet, mul_comm]

theorem colVec_mul (A g : Matrix (Fin m) (Fin m) K) (r : ℕ) :
    colVec (A * g) r = A *ᵥ colVec g r := by
  unfold colVec
  split_ifs
  · ext j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp

theorem prefixCols_mul (A g : Matrix (Fin m) (Fin m) K) (a : ℕ) :
    prefixCols (A * g) a = (prefixCols g a).map (A *ᵥ ·) := by
  simp [prefixCols, List.map_map, Function.comp_def, colVec_mul]

/-- An upper triangular change of a frame multiplies the determinant by the product of the
leading diagonal entries. -/
theorem rowsDet_prefixCols_mul (g b : Matrix (Fin m) (Fin m) K) (hb : b.IsUpperTriangular)
    (a : ℕ) : ∀ l r : List (Fin m → K), l.length + a ≤ m →
    rowsDet (l ++ (prefixCols (g * b) a ++ r)) =
      HigherTeichmuller.diagProd b a * rowsDet (l ++ (prefixCols g a ++ r)) := by
  induction a with
  | zero => intro l r _; simp [HigherTeichmuller.diagProd]
  | succ a ih =>
    intro l r hl
    have ha : a < m := by omega
    have hla : (l ++ prefixCols g a).length < m := by simp; omega
    have hprod : HigherTeichmuller.diagProd b (a + 1) =
        HigherTeichmuller.diagProd b a * b ⟨a, ha⟩ ⟨a, ha⟩ := by
      simp only [HigherTeichmuller.diagProd]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨a, ha⟩ : Fin m)),
        ← Finset.mul_prod_erase Finset.univ
          (fun x : Fin m => if (x : ℕ) < a then b x x else 1) (Finset.mem_univ (⟨a, ha⟩ : Fin m)),
        if_pos (Nat.lt_succ_self a), if_neg (lt_irrefl a), one_mul, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun x hx => if_congr ?_ rfl rfl
      have : (x : ℕ) ≠ a := fun h => Finset.ne_of_mem_erase hx (Fin.ext h)
      omega
    have hcol : colVec (g * b) a = ∑ s : Fin m, b s ⟨a, ha⟩ • colVec g s := by
      ext j
      simp [colVec, ha, Matrix.mul_apply, mul_comm]
    rw [prefixCols_succ, List.append_assoc, ih l _ (by omega), hprod, mul_assoc]
    congr 1
    rw [← List.append_assoc, List.singleton_append, ← rowsDetLinear_apply _ r hla, hcol, map_sum,
      Finset.sum_eq_single (⟨a, ha⟩ : Fin m)]
    · rw [map_smul, rowsDetLinear_apply, smul_eq_mul, prefixCols_succ]
      simp
    · intro s _ hs
      rw [map_smul, rowsDetLinear_apply, smul_eq_mul]
      rcases lt_or_gt_of_ne (fun h => hs (Fin.ext h) : (s : ℕ) ≠ a) with h | h
      · rw [rowsDet_eq_zero_of_mem _ r (List.mem_append.2 (Or.inr (colVec_mem_prefixCols g h)))
          hla, mul_zero]
      · rw [hb (show id (⟨a, ha⟩ : Fin m) < id s from h), zero_mul]
    · simp

/-! ### The three-term relation -/

/-- **The Plücker relation.**  With `m - 2` vectors fixed, the four vectors `p, q, r, w` satisfy
`[pq][rw] + [qr][pw] + [rp][qw] = 0`. -/
theorem rowsDet_plucker (l : List (Fin m → K)) (hl : l.length + 2 = m) (p q r w : Fin m → K)
    (h : rowsDet (l ++ [p, q]) ≠ 0) :
    rowsDet (l ++ [p, q]) * rowsDet (l ++ [r, w]) + rowsDet (l ++ [q, r]) * rowsDet (l ++ [p, w]) +
      rowsDet (l ++ [r, p]) * rowsDet (l ++ [q, w]) = 0 := by
  set M := rowsMatrix (l ++ [p, q])
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 h
  set c := r ᵥ* M⁻¹
  have hr : r = ∑ i, c i • M i := by
    have h1 : r = c ᵥ* M := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M hu, Matrix.vecMul_one]
    conv_lhs => rw [h1]
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  have hp' : l.length < m := by omega
  have hq' : l.length + 1 < m := by omega
  let i₁ : Fin m := ⟨l.length, hp'⟩
  let i₂ : Fin m := ⟨l.length + 1, hq'⟩
  have hrow : ∀ i : Fin m, M i = (l ++ [p, q]).getD i 0 := fun i => rfl
  have key : ∀ x, rowsDet (l ++ [r, x]) =
      c i₁ * rowsDet (l ++ [p, x]) + c i₂ * rowsDet (l ++ [q, x]) := by
    intro x
    rw [← rowsDetLinear_apply l [x] hp', hr, map_sum,
      Finset.sum_eq_add i₁ i₂ (by simp [i₁, i₂, Fin.ext_iff])]
    · simp only [map_smul, rowsDetLinear_apply, smul_eq_mul]
      simp [hrow, i₁, i₂, List.getD_eq_getElem?_getD]
    · intro i _ hi
      have h1 : (i : ℕ) < l.length := by
        have h1 : (i : ℕ) ≠ l.length := fun h => hi.1 (Fin.ext h)
        have h2 : (i : ℕ) ≠ l.length + 1 := fun h => hi.2 (Fin.ext h)
        have := i.2
        omega
      rw [map_smul, rowsDetLinear_apply, rowsDet_eq_zero_of_mem l [x] _ hp', smul_zero]
      simp [hrow, List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
        List.getElem?_eq_getElem h1]
    · simp
    · simp
  have hz : ∀ x, rowsDet (l ++ [x, x]) = 0 := fun x => by
    simpa using rowsDet_eq_zero_of_mem (l ++ [x]) [] (u := x) (by simp) (by simpa using hq')
  have hqr : rowsDet (l ++ [q, r]) = -rowsDet (l ++ [r, q]) := rowsDet_swap l [] q r hq'
  have hqp : rowsDet (l ++ [q, p]) = -rowsDet (l ++ [p, q]) := rowsDet_swap l [] q p hq'
  rw [hqr, key w, key q, key p, hz q, hz p, hqp]
  ring

/-! ### Minors of frames -/

private theorem getD_col {k : ℕ} (g : Fin k → GL (Fin m) K) {a : Fin k → ℕ} (hle : ∀ i, a i ≤ m)
    (i : Fin k) (r : Fin (a i)) :
    (prefixCols (g i : Matrix (Fin m) (Fin m) K) (a i)).getD r 0 =
      HigherTeichmuller.colFrames g i (Fin.castLE (hle i) r) := by
  have h : (r : ℕ) < m := r.2.trans_le (hle i)
  rw [prefixCols_getD _ r.2, colVec, dif_pos h]
  rfl

/-- The minor of three frames is the determinant of the list of their first vectors. -/
theorem wedgeMinor_three (g : Fin 3 → GL (Fin m) K) (a : Fin 3 → ℕ) (h : a 0 + a 1 + a 2 = m) :
    HigherTeichmuller.wedgeMinor (HigherTeichmuller.colFrames g) a =
      rowsDet (prefixCols (g 0 : Matrix (Fin m) (Fin m) K) (a 0) ++
        (prefixCols (g 1 : Matrix (Fin m) (Fin m) K) (a 1) ++
          prefixCols (g 2 : Matrix (Fin m) (Fin m) K) (a 2))) := by
  have hsum : ∑ i, a i = m := by rw [Fin.sum_univ_three, h]
  rw [HigherTeichmuller.wedgeMinor, dif_pos hsum, rowsDet]
  refine congrArg Matrix.det ?_
  ext j c
  obtain ⟨⟨i, r⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr hsum)).surjective j
  have hle : ∀ i, a i ≤ m := fun i => by fin_cases i <;> simp <;> omega
  have hv : (((finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, r⟩ : Fin m) : ℕ) =
      (∑ t : Fin i, a (Fin.castLE i.2.le t)) + r := finSigmaFinEquiv_apply ⟨i, r⟩
  simp only [rowsMatrix, Matrix.of_apply, hv]
  let f : ((i : Fin 3) × Fin (a i)) → Fin m → K := fun p =>
    HigherTeichmuller.colFrames g p.1 (Fin.castLE (hle p.1) p.2)
  show f (finSigmaFinEquiv.symm (Fin.cast hsum.symm ((finSigmaFinEquiv.trans (finCongr hsum))
    ⟨i, r⟩))) c = _
  rw [show finSigmaFinEquiv.symm (Fin.cast hsum.symm ((finSigmaFinEquiv.trans (finCongr hsum))
    ⟨i, r⟩)) = ⟨i, r⟩ from (finSigmaFinEquiv.trans (finCongr hsum)).symm_apply_apply _]
  refine congrFun (Eq.trans (getD_col g hle i r).symm ?_) c
  fin_cases i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right,
      List.getElem?_append_left]
  · simp [Fin.sum_univ_two, List.getD_eq_getElem?_getD, Nat.add_assoc]

/-- The minor of four frames is the determinant of the list of their first vectors. -/
theorem wedgeMinor_four (g : Fin 4 → GL (Fin m) K) (a : Fin 4 → ℕ)
    (h : a 0 + a 1 + a 2 + a 3 = m) :
    HigherTeichmuller.wedgeMinor (HigherTeichmuller.colFrames g) a =
      rowsDet (prefixCols (g 0 : Matrix (Fin m) (Fin m) K) (a 0) ++
        (prefixCols (g 1 : Matrix (Fin m) (Fin m) K) (a 1) ++
          (prefixCols (g 2 : Matrix (Fin m) (Fin m) K) (a 2) ++
            prefixCols (g 3 : Matrix (Fin m) (Fin m) K) (a 3)))) := by
  have hsum : ∑ i, a i = m := by rw [Fin.sum_univ_four, h]
  rw [HigherTeichmuller.wedgeMinor, dif_pos hsum, rowsDet]
  refine congrArg Matrix.det ?_
  ext j c
  obtain ⟨⟨i, r⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr hsum)).surjective j
  have hle : ∀ i, a i ≤ m := fun i => by fin_cases i <;> simp <;> omega
  have hv : (((finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, r⟩ : Fin m) : ℕ) =
      (∑ t : Fin i, a (Fin.castLE i.2.le t)) + r := finSigmaFinEquiv_apply ⟨i, r⟩
  simp only [rowsMatrix, Matrix.of_apply, hv]
  let f : ((i : Fin 4) × Fin (a i)) → Fin m → K := fun p =>
    HigherTeichmuller.colFrames g p.1 (Fin.castLE (hle p.1) p.2)
  show f (finSigmaFinEquiv.symm (Fin.cast hsum.symm ((finSigmaFinEquiv.trans (finCongr hsum))
    ⟨i, r⟩))) c = _
  rw [show finSigmaFinEquiv.symm (Fin.cast hsum.symm ((finSigmaFinEquiv.trans (finCongr hsum))
    ⟨i, r⟩)) = ⟨i, r⟩ from (finSigmaFinEquiv.trans (finCongr hsum)).symm_apply_apply _]
  refine congrFun (Eq.trans (getD_col g hle i r).symm ?_) c
  fin_cases i
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right,
      List.getElem?_append_left]
  · simp [Fin.sum_univ_two, List.getD_eq_getElem?_getD, List.getElem?_append_right, Nat.add_assoc,
      List.getElem?_append_left]
  · simp [Fin.sum_univ_three, List.getD_eq_getElem?_getD, Nat.add_assoc]

end FockGoncharov
