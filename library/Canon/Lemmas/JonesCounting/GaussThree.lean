import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# The Gauss sum of a quadratic form over the integers modulo three

For a cube root of unity `ω` in a commutative ring (`ω ^ 2 + ω + 1 = 0`) and a symmetric matrix
`M` over the integers modulo `3`, the sum of `ω ^ (xᵀ M x)` over all vectors `x` is, up to sign,
a power of `1 + 2 ω` (whose square is `-3`). The sign and the exponent are found by eliminating
one variable after the other; the elimination is written for a matrix given by the list of its
rows, with the operations on lists that the typed layer of polynomial time has.

* `JonesCounting.cubeChar`, `JonesCounting.quadGaussSum`: the character and the sum.
* `JonesCounting.quadGaussSum_eq_three_mul`, `JonesCounting.quadGaussSum_eq_mul`: the two
  steps, for a variable that does not occur and for a vector on which the form does not vanish.
* `JonesCounting.gaussThree`: the elimination on a table, giving the sign and the exponent.
* `JonesCounting.quadGaussSum_eq_gaussThree`: the sum of a symmetric matrix is the sign times
  the power of `1 + 2 ω` that the elimination gives on a table of the matrix.
-/

namespace JonesCounting

open Matrix

variable {R : Type*} [CommRing R]

/-- The additive character `a ↦ ω ^ a` of the integers modulo `3`, for an element `ω` of a
commutative ring (a character when `ω ^ 3 = 1`). -/
def cubeChar (ω : R) (a : ZMod 3) : R :=
  ω ^ a.val

/-- The character takes the value `1` at `0`. -/
theorem cubeChar_zero (ω : R) : cubeChar ω 0 = 1 := by
  rw [cubeChar, ZMod.val_zero, pow_zero]

/-- The character of a sum is the product of the characters, for a cube root of unity. -/
theorem cubeChar_add {ω : R} (hω : ω ^ 3 = 1) (a b : ZMod 3) :
    cubeChar ω (a + b) = cubeChar ω a * cubeChar ω b := by
  rw [cubeChar, cubeChar, cubeChar, ← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ hω]

/-- The Gauss sum of the quadratic form with matrix `M` over the integers modulo `3`: the sum
of `ω ^ (xᵀ M x)` over all vectors `x`. -/
def quadGaussSum (ω : R) {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 3)) : R :=
  ∑ x : Fin n → ZMod 3, cubeChar ω (x ⬝ᵥ M *ᵥ x)

/-- The Gauss sum of the form in no variable is `1`. -/
theorem quadGaussSum_zero (ω : R) (M : Matrix (Fin 0) (Fin 0) (ZMod 3)) :
    quadGaussSum ω M = 1 := by
  simp [quadGaussSum, dotProduct, cubeChar_zero]

/-- The Gauss sum in one variable: the sum of `ω ^ (d t ^ 2)` over `t` is `1 + 2 ω ^ d`. -/
theorem sum_cubeChar_mul_sq (ω : R) (d : ZMod 3) :
    ∑ t : ZMod 3, cubeChar ω (d * t ^ 2) = 1 + 2 * cubeChar ω d := by
  have h : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h2 : (2 : ZMod 3) ^ 2 = 1 := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h2, one_pow, mul_one, zero_pow two_ne_zero, mul_zero, cubeChar_zero]
  ring

variable {k : ℕ}

/-- The value of a quadratic form with symmetric matrix on a vector, in terms of the first
coordinate `t` and the others `z`. -/
theorem cons_dotProduct_mulVec_cons {M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 3)}
    (hM : M.IsSymm) (t : ZMod 3) (z : Fin k → ZMod 3) :
    (Fin.cons t z : Fin (k + 1) → ZMod 3) ⬝ᵥ M *ᵥ (Fin.cons t z : Fin (k + 1) → ZMod 3) =
      M 0 0 * t ^ 2 + 2 * t * ∑ b, M 0 b.succ * z b +
        z ⬝ᵥ M.submatrix Fin.succ Fin.succ *ᵥ z := by
  have h1 : ∀ i : Fin k, M i.succ 0 = M 0 i.succ := fun i => hM.apply _ _
  have h2 : ∑ i : Fin k, z i * (M 0 i.succ * t) = t * ∑ b, M 0 b.succ * z b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    submatrix_apply, h1, mul_add, Finset.sum_add_distrib, h2]
  ring

/-- The Gauss sum as a sum over the first coordinate and the others. -/
theorem quadGaussSum_succ (ω : R) {M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 3)}
    (hM : M.IsSymm) :
    quadGaussSum ω M = ∑ z : Fin k → ZMod 3, ∑ t : ZMod 3,
      cubeChar ω (M 0 0 * t ^ 2 + 2 * t * ∑ b, M 0 b.succ * z b +
        z ⬝ᵥ M.submatrix Fin.succ Fin.succ *ᵥ z) := by
  rw [quadGaussSum, ← (Fin.consEquiv fun _ : Fin (k + 1) => ZMod 3).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ =>
    congrArg _ (cons_dotProduct_mulVec_cons hM t z)

/-- The value of a quadratic form with symmetric matrix on a sum of two vectors. -/
theorem add_dotProduct_mulVec_add {N : Matrix (Fin k) (Fin k) (ZMod 3)} (hN : N.IsSymm)
    (y w : Fin k → ZMod 3) :
    (y + w) ⬝ᵥ N *ᵥ (y + w) = y ⬝ᵥ N *ᵥ y + 2 * (N *ᵥ w) ⬝ᵥ y + w ⬝ᵥ N *ᵥ w := by
  have h : w ⬝ᵥ N *ᵥ y = (N *ᵥ w) ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hN.eq]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h, dotProduct_comm y (N *ᵥ w)]
  ring

/-- **A variable that does not occur.** If the first row of a symmetric matrix vanishes, its
Gauss sum is three times that of the matrix without the first row and column. -/
theorem quadGaussSum_eq_three_mul (ω : R) {M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 3)}
    (hM : M.IsSymm) (h : ∀ b, M 0 b = 0) :
    quadGaussSum ω M = 3 * quadGaussSum ω (M.submatrix Fin.succ Fin.succ) := by
  rw [quadGaussSum_succ ω hM, quadGaussSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [h, zero_mul, Finset.sum_const_zero, mul_zero, zero_add, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]

/-- **Elimination of a variable.** Let `v` be a vector with first coordinate `1` on which the
quadratic form of a symmetric matrix `M` over the integers modulo `3` takes a value `d ≠ 0`.
Then the Gauss sum of `M` is `1 + 2 ω ^ d` times the Gauss sum of `M - d⁻¹ (M v) (M v)ᵀ`
without its first row and column. -/
theorem quadGaussSum_eq_mul {ω : R} (hω : ω ^ 3 = 1)
    {M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 3)} (hM : M.IsSymm) (w : Fin k → ZMod 3)
    (hd : (Fin.cons 1 w : Fin (k + 1) → ZMod 3) ⬝ᵥ M *ᵥ Fin.cons 1 w ≠ 0) :
    quadGaussSum ω M =
      (1 + 2 * cubeChar ω ((Fin.cons 1 w : Fin (k + 1) → ZMod 3) ⬝ᵥ M *ᵥ Fin.cons 1 w)) *
        quadGaussSum ω
          ((M - ((Fin.cons 1 w : Fin (k + 1) → ZMod 3) ⬝ᵥ M *ᵥ Fin.cons 1 w)⁻¹ •
            vecMulVec (M *ᵥ Fin.cons 1 w) (M *ᵥ Fin.cons 1 w)).submatrix Fin.succ Fin.succ) := by
  set v : Fin (k + 1) → ZMod 3 := Fin.cons 1 w with hv
  set d : ZMod 3 := v ⬝ᵥ M *ᵥ v with hd'
  set N := M.submatrix Fin.succ Fin.succ with hN
  have hNs : N.IsSymm := hM.submatrix _
  -- the first row after the change of variables
  set r : Fin k → ZMod 3 := fun b => (M *ᵥ v) b.succ with hr
  have hr' : ∀ y : Fin k → ZMod 3, r ⬝ᵥ y = ∑ b, M 0 b.succ * y b + (N *ᵥ w) ⬝ᵥ y := by
    intro y
    simp only [hr, hv, dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      mul_one, add_mul, Finset.sum_add_distrib, hN, submatrix_apply, hM.apply 0 _]
  have hdw : d = M 0 0 + 2 * ∑ b, M 0 b.succ * w b + w ⬝ᵥ N *ᵥ w := by
    rw [hd', hv, cons_dotProduct_mulVec_cons hM]
    ring
  -- the form in the new variables, with the square completed
  have key : ∀ (t : ZMod 3) (y : Fin k → ZMod 3),
      M 0 0 * t ^ 2 + 2 * t * ∑ b, M 0 b.succ * (y + t • w) b + (y + t • w) ⬝ᵥ N *ᵥ (y + t • w) =
        d * (t + d⁻¹ * r ⬝ᵥ y) ^ 2 + (y ⬝ᵥ N *ᵥ y - d⁻¹ * (r ⬝ᵥ y) ^ 2) := by
    intro t y
    have h1 : ∑ b, M 0 b.succ * (y + t • w) b =
        ∑ b, M 0 b.succ * y b + t * ∑ b, M 0 b.succ * w b := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun b _ => by ring
    have hdd : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
    rw [add_dotProduct_mulVec_add hNs, h1, mulVec_smul, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, hr' y]
    simp only [smul_eq_mul]
    linear_combination (-t ^ 2) * hdw -
      (2 * t * (∑ b, M 0 b.succ * y b + (N *ᵥ w) ⬝ᵥ y) +
        d⁻¹ * (∑ b, M 0 b.succ * y b + (N *ᵥ w) ⬝ᵥ y) ^ 2) * hdd
  -- the form that is left
  have hquot : ∀ y : Fin k → ZMod 3,
      y ⬝ᵥ ((M - d⁻¹ • vecMulVec (M *ᵥ v) (M *ᵥ v)).submatrix Fin.succ Fin.succ) *ᵥ y =
        y ⬝ᵥ N *ᵥ y - d⁻¹ * (r ⬝ᵥ y) ^ 2 := by
    intro y
    have h2 : ((M - d⁻¹ • vecMulVec (M *ᵥ v) (M *ᵥ v)).submatrix Fin.succ Fin.succ) =
        N - d⁻¹ • vecMulVec r r := by
      ext a b
      simp [hN, hr, vecMulVec_apply]
    have h3 : y ⬝ᵥ vecMulVec r r *ᵥ y = (r ⬝ᵥ y) ^ 2 := by
      rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm y r,
        sq]
    rw [h2, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, h3, smul_eq_mul]
  -- change the variables for each value of the first coordinate, then sum over it
  have hshear : ∀ t : ZMod 3, ∑ z : Fin k → ZMod 3,
      cubeChar ω (M 0 0 * t ^ 2 + 2 * t * ∑ b, M 0 b.succ * z b + z ⬝ᵥ N *ᵥ z) =
        ∑ y : Fin k → ZMod 3, cubeChar ω (d * (t + d⁻¹ * r ⬝ᵥ y) ^ 2 +
          (y ⬝ᵥ N *ᵥ y - d⁻¹ * (r ⬝ᵥ y) ^ 2)) := fun t =>
    (Fintype.sum_equiv (Equiv.addRight (t • w)) _ _ fun y => (congrArg _ (key t y)).symm).symm
  rw [quadGaussSum_succ ω hM, quadGaussSum, Finset.mul_sum, Finset.sum_comm,
    Finset.sum_congr rfl fun t _ => hshear t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hquot y, ← sum_cubeChar_mul_sq, Finset.sum_mul]
  exact Fintype.sum_equiv (Equiv.addRight (d⁻¹ * r ⬝ᵥ y)) _ _ fun t => cubeChar_add hω _ _

/-! ### The elimination on a table -/

/-- The dot product of two lists. -/
def listDot (u v : List (ZMod 3)) : ZMod 3 :=
  (List.zipWith (· * ·) u v).sum

/-- The value at a list `v` of the quadratic form whose matrix is given by the list `L` of its
rows. -/
def listQuad (L : List (List (ZMod 3))) (v : List (ZMod 3)) : ZMod 3 :=
  listDot v (L.map fun row => listDot row v)

/-- The list with the same last nonzero member and `0` at all other places. -/
def keepLast (r : List (ZMod 3)) : List (ZMod 3) :=
  r.foldr (fun a acc => (if acc.all (fun b => decide (b = 0)) then a else 0) :: acc) []

/-- The rows of `N - c u uᵀ`, for a matrix given by the list `N` of its rows. -/
def rankOneSub (c : ZMod 3) (u : List (ZMod 3)) (N : List (List (ZMod 3))) :
    List (List (ZMod 3)) :=
  List.zipWith (fun row a => List.zipWith (fun n b => n - c * a * b) row u) N u

/-- A vector with first coordinate `1` on which the quadratic form of the matrix with rows `L`
does not vanish (if the first row of the matrix is not zero): the first of `e₀`, `e₀ + w` and
`e₀ + 2 w` on which it does not, `w` being the first row without its first member and with only
its last nonzero member kept. -/
def pivotVector (L : List (List (ZMod 3))) : List (ZMod 3) :=
  if listQuad L (1 :: (keepLast (L.head?.getD []).tail).map fun _ => 0) ≠ 0 then
    1 :: (keepLast (L.head?.getD []).tail).map fun _ => 0
  else if listQuad L (1 :: keepLast (L.head?.getD []).tail) ≠ 0 then
    1 :: keepLast (L.head?.getD []).tail
  else 1 :: (keepLast (L.head?.getD []).tail).map fun a => 2 * a

/-- The rows of the matrix that is left when the first variable is eliminated along the
vector `v`: the rows of `M - d⁻¹ (M v) (M v)ᵀ` without the first row and column, `d` being the
value of the form at `v`. -/
def elimList (L : List (List (ZMod 3))) (v : List (ZMod 3)) : List (List (ZMod 3)) :=
  rankOneSub (listQuad L v)⁻¹ (L.map fun row => listDot row v).tail (L.tail.map List.tail)

/-- One step of the elimination, on the rows of a matrix together with a sign and an exponent
in unary: a first row of zeros is dropped with its column (sign changed, exponent raised by
`2`); otherwise the first variable is eliminated along the pivot vector (exponent raised by
`1`, sign changed if the form takes the value `2` there). -/
def gaussStep (S : List (List (ZMod 3)) × Bool × List Unit) :
    List (List (ZMod 3)) × Bool × List Unit :=
  if (S.1.head?.getD []).all (fun b => decide (b = 0)) then
    (S.1.tail.map List.tail, !S.2.1, () :: () :: S.2.2)
  else
    (elimList S.1 (pivotVector S.1),
      xor S.2.1 (decide (listQuad S.1 (pivotVector S.1) = 2)), () :: S.2.2)

/-- **The elimination.** For a table of integers modulo `3`, read as the rows of a symmetric
matrix, a sign bit `s` and a list of `m` units such that the Gauss sum of the matrix is
`(-1) ^ s * (1 + 2 ω) ^ m`: one step of elimination for each row. -/
def gaussThree (T : List (List (Fin 3))) : Bool × List Unit :=
  (T.foldl (fun S _ => gaussStep S)
    (T.map fun row => row.map fun a : Fin 3 => ((a : ℕ) : ZMod 3), false, [])).2

/-- The list of the rows of a matrix, each row the list of its entries. -/
def rowList {α : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) α) : List (List α) :=
  List.ofFn fun i => List.ofFn (M i)

/-- The list of the values of a function without its first member. -/
theorem tail_ofFn {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    (List.ofFn f).tail = List.ofFn fun i => f i.succ := by
  rw [List.ofFn_succ, List.tail_cons]

/-- Two lists of values combined member by member. -/
theorem zipWith_ofFn {α β γ : Type*} (g : α → β → γ) {n : ℕ} (a : Fin n → α) (b : Fin n → β) :
    List.zipWith g (List.ofFn a) (List.ofFn b) = List.ofFn fun i => g (a i) (b i) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, ih]

/-- A list of length `n` is the list of the values of a function on `Fin n`. -/
theorem exists_eq_ofFn {α : Type*} {n : ℕ} (l : List α) (h : l.length = n) :
    ∃ f : Fin n → α, l = List.ofFn f := by
  subst h
  exact ⟨l.get, (List.ofFn_get l).symm⟩

/-- The dot product of two lists of values is the dot product of the vectors. -/
theorem listDot_ofFn (u v : Fin k → ZMod 3) :
    listDot (List.ofFn u) (List.ofFn v) = u ⬝ᵥ v := by
  rw [listDot, zipWith_ofFn, List.sum_ofFn, dotProduct]

/-- The products of the rows of a matrix with a vector. -/
theorem map_listDot_rowList {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 3))
    (x : Fin n → ZMod 3) :
    ((rowList M).map fun row => listDot row (List.ofFn x)) = List.ofFn (M *ᵥ x) := by
  rw [rowList, List.map_ofFn]
  exact congrArg _ (funext fun i => listDot_ofFn _ _)

/-- The value of the form on a list of values is its value on the vector. -/
theorem listQuad_rowList (M : Matrix (Fin k) (Fin k) (ZMod 3)) (x : Fin k → ZMod 3) :
    listQuad (rowList M) (List.ofFn x) = x ⬝ᵥ M *ᵥ x := by
  rw [listQuad, map_listDot_rowList, listDot_ofFn]

/-- The rows of a matrix without its first row and column. -/
theorem map_tail_tail_rowList {α : Type*} {m n : ℕ} (M : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    (rowList M).tail.map List.tail = rowList (M.submatrix Fin.succ Fin.succ) := by
  rw [rowList, tail_ofFn, List.map_ofFn]
  exact congrArg _ (funext fun i => tail_ofFn _)

/-- The rows of `N - c u uᵀ`. -/
theorem rankOneSub_rowList (c : ZMod 3) (u : Fin k → ZMod 3)
    (N : Matrix (Fin k) (Fin k) (ZMod 3)) :
    rankOneSub c (List.ofFn u) (rowList N) = rowList (N - c • vecMulVec u u) := by
  rw [rankOneSub, rowList, zipWith_ofFn]
  refine congrArg _ (funext fun i => ?_)
  rw [zipWith_ofFn]
  refine congrArg _ (funext fun j => ?_)
  rw [sub_apply, smul_apply, vecMulVec_apply, smul_eq_mul, mul_assoc]

/-- The rows that are left when the first variable is eliminated along a vector. -/
theorem elimList_rowList (M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 3))
    (v : Fin (k + 1) → ZMod 3) :
    elimList (rowList M) (List.ofFn v) =
      rowList ((M - (v ⬝ᵥ M *ᵥ v)⁻¹ • vecMulVec (M *ᵥ v) (M *ᵥ v)).submatrix
        Fin.succ Fin.succ) := by
  rw [elimList, listQuad_rowList, map_listDot_rowList, tail_ofFn, map_tail_tail_rowList,
    rankOneSub_rowList]
  refine congrArg _ ?_
  ext a b
  simp [vecMulVec_apply]


/-- The first step of `keepLast`. -/
theorem keepLast_cons (a : ZMod 3) (l : List (ZMod 3)) :
    keepLast (a :: l) =
      (if (keepLast l).all (fun b => decide (b = 0)) then a else 0) :: keepLast l :=
  rfl

/-- `keepLast` keeps the length. -/
theorem length_keepLast (l : List (ZMod 3)) : (keepLast l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [keepLast_cons, List.length_cons, List.length_cons, ih]

/-- `keepLast` gives a list of zeros exactly for a list of zeros. -/
theorem all_keepLast (l : List (ZMod 3)) :
    (keepLast l).all (fun b => decide (b = 0)) = l.all (fun b => decide (b = 0)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [keepLast_cons, List.all_cons, List.all_cons, ih]
    cases h : l.all (fun b => decide (b = 0)) <;> simp

/-- The dot product of a list of zeros with any list is zero. -/
theorem listDot_eq_zero_of_all {l : List (ZMod 3)} (h : l.all (fun b => decide (b = 0)) = true)
    (w : List (ZMod 3)) : listDot l w = 0 := by
  induction l generalizing w with
  | nil => simp [listDot]
  | cons a l ih =>
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases w with
    | nil => simp [listDot]
    | cons b w =>
      have h2 := ih h.2 w
      rw [listDot] at h2 ⊢
      rw [List.zipWith_cons_cons, List.sum_cons, h2, h.1, zero_mul, add_zero]

/-- The dot product of a list with `keepLast` of it vanishes only for a list of zeros. -/
theorem all_of_listDot_keepLast_eq_zero (l : List (ZMod 3))
    (h : listDot l (keepLast l) = 0) : l.all (fun b => decide (b = 0)) = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : listDot (a :: l) (keepLast (a :: l)) =
        a * (if (keepLast l).all (fun b => decide (b = 0)) then a else 0) +
          listDot l (keepLast l) := by
      rw [keepLast_cons, listDot, listDot, List.zipWith_cons_cons, List.sum_cons]
    rw [h1, all_keepLast] at h
    cases hl : l.all (fun b => decide (b = 0)) with
    | true =>
      rw [hl, if_pos rfl, listDot_eq_zero_of_all hl, add_zero] at h
      rw [List.all_cons, hl, Bool.and_true, decide_eq_true_eq]
      exact mul_self_eq_zero.1 h
    | false =>
      rw [hl, if_neg Bool.false_ne_true, mul_zero, zero_add] at h
      rw [ih h] at hl
      cases hl


/-- The first row of a matrix vanishes exactly when the first row of the list of its rows
consists of zeros. -/
theorem all_head_rowList (M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 3)) :
    ((rowList M).head?.getD []).all (fun b => decide (b = 0)) = true ↔ ∀ b, M 0 b = 0 := by
  rw [rowList, List.ofFn_succ, List.head?_cons, Option.getD_some, List.all_eq_true]
  simp only [decide_eq_true_eq, List.forall_mem_ofFn_iff]

/-- **The pivot vector.** For a symmetric matrix whose first row is not zero, the pivot vector
has first coordinate `1` and the quadratic form does not vanish on it. -/
theorem exists_pivotVector_rowList {M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 3)}
    (hM : M.IsSymm) (h : ¬ ∀ b, M 0 b = 0) :
    ∃ w : Fin k → ZMod 3, pivotVector (rowList M) = List.ofFn (Fin.cons 1 w : Fin (k + 1) → _) ∧
      (Fin.cons 1 w : Fin (k + 1) → ZMod 3) ⬝ᵥ M *ᵥ Fin.cons 1 w ≠ 0 := by
  have hrow : ((rowList M).head?.getD []).tail = List.ofFn fun b : Fin k => M 0 b.succ := by
    rw [rowList, List.ofFn_succ, List.head?_cons, Option.getD_some, tail_ofFn]
  obtain ⟨w, hw⟩ := exists_eq_ofFn (keepLast (List.ofFn fun b : Fin k => M 0 b.succ))
    ((length_keepLast _).trans List.length_ofFn)
  have hcons : ∀ x : Fin k → ZMod 3,
      (1 : ZMod 3) :: List.ofFn x = List.ofFn (Fin.cons 1 x : Fin (k + 1) → _) :=
    fun x => (List.ofFn_cons 1 x).symm
  have hq : ∀ x : Fin k → ZMod 3, listQuad (rowList M) (1 :: List.ofFn x) =
      (Fin.cons 1 x : Fin (k + 1) → ZMod 3) ⬝ᵥ M *ᵥ Fin.cons 1 x := fun x => by
    rw [hcons, listQuad_rowList]
  rw [pivotVector, hrow, hw, List.map_ofFn, List.map_ofFn, hq, hq]
  by_cases h1 : (Fin.cons 1 ((fun _ => 0) ∘ w) : Fin (k + 1) → ZMod 3) ⬝ᵥ
      M *ᵥ Fin.cons 1 ((fun _ => 0) ∘ w) ≠ 0
  · exact ⟨_, by rw [if_pos h1, hcons], h1⟩
  by_cases h2 : (Fin.cons 1 w : Fin (k + 1) → ZMod 3) ⬝ᵥ M *ᵥ Fin.cons 1 w ≠ 0
  · exact ⟨_, by rw [if_neg h1, if_pos h2, hcons], h2⟩
  refine ⟨_, by rw [if_neg h1, if_neg h2, hcons], ?_⟩
  rw [not_not, cons_dotProduct_mulVec_cons hM] at h1 h2
  rw [cons_dotProduct_mulVec_cons hM]
  -- the corner vanishes
  have h00 : M 0 0 = 0 := by
    simpa [dotProduct] using h1
  -- the rest of the first row does not
  have hc : ∑ b, M 0 b.succ * w b ≠ 0 := by
    intro hc
    have h3 := all_of_listDot_keepLast_eq_zero (List.ofFn fun b : Fin k => M 0 b.succ)
      (by rw [hw, listDot_ofFn]; exact hc)
    rw [List.all_eq_true] at h3
    refine h fun b => ?_
    refine Fin.cases h00 (fun b => ?_) b
    simpa using h3 (M 0 b.succ) (List.mem_ofFn.2 ⟨b, rfl⟩)
  have h4 : ∑ b, M 0 b.succ * ((fun a => 2 * a) ∘ w) b = 2 * ∑ b, M 0 b.succ * w b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [Function.comp_apply]; ring
  have h5 : ((fun a => 2 * a) ∘ w) ⬝ᵥ M.submatrix Fin.succ Fin.succ *ᵥ ((fun a => 2 * a) ∘ w) =
      4 * (w ⬝ᵥ M.submatrix Fin.succ Fin.succ *ᵥ w) := by
    have h6 : (fun a => 2 * a) ∘ w = (2 : ZMod 3) • w := rfl
    rw [h6, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [h4, h5, h00]
  rw [h00] at h2
  generalize ∑ b, M 0 b.succ * w b = c at hc h2 ⊢
  generalize w ⬝ᵥ M.submatrix Fin.succ Fin.succ *ᵥ w = e at h2 ⊢
  revert c e
  decide


/-- **One step of the elimination is correct.** On the rows of a symmetric matrix in `k + 1`
variables, a step gives the rows of a symmetric matrix in `k` variables, and the product of
the signed power of `1 + 2 ω` with the Gauss sum does not change. -/
theorem gaussStep_rowList {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    {M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 3)} (hM : M.IsSymm) (s : Bool)
    (c : List Unit) :
    ∃ (M' : Matrix (Fin k) (Fin k) (ZMod 3)) (s' : Bool) (c' : List Unit), M'.IsSymm ∧
      gaussStep (rowList M, s, c) = (rowList M', s', c') ∧
      (if s' then -1 else 1) * (1 + 2 * ω) ^ c'.length * quadGaussSum ω M' =
        (if s then -1 else 1) * (1 + 2 * ω) ^ c.length * quadGaussSum ω M := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  by_cases h : ∀ b, M 0 b = 0
  · refine ⟨M.submatrix Fin.succ Fin.succ, !s, () :: () :: c, hM.submatrix _, ?_, ?_⟩
    · rw [gaussStep, if_pos ((all_head_rowList M).2 h), map_tail_tail_rowList]
    · rw [quadGaussSum_eq_three_mul ω hM h, List.length_cons, List.length_cons]
      cases s
      · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
        linear_combination (-4 * (1 + 2 * ω) ^ c.length *
          quadGaussSum ω (M.submatrix Fin.succ Fin.succ)) * hω
      · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]
        linear_combination (4 * (1 + 2 * ω) ^ c.length *
          quadGaussSum ω (M.submatrix Fin.succ Fin.succ)) * hω
  · obtain ⟨w, hw, hd⟩ := exists_pivotVector_rowList hM h
    have hsymm : (vecMulVec (M *ᵥ (Fin.cons 1 w : Fin (k + 1) → ZMod 3))
        (M *ᵥ (Fin.cons 1 w : Fin (k + 1) → ZMod 3))).IsSymm :=
      IsSymm.ext fun i j => by rw [vecMulVec_apply, vecMulVec_apply, mul_comm]
    refine ⟨_, xor s (decide ((Fin.cons 1 w : Fin (k + 1) → ZMod 3) ⬝ᵥ M *ᵥ Fin.cons 1 w = 2)),
      () :: c, (hM.sub (hsymm.smul
        ((Fin.cons 1 w : Fin (k + 1) → ZMod 3) ⬝ᵥ M *ᵥ Fin.cons 1 w)⁻¹)).submatrix Fin.succ,
      ?_, ?_⟩
    · rw [gaussStep, if_neg (mt (all_head_rowList M).1 h), hw, elimList_rowList,
        listQuad_rowList]
    · rw [quadGaussSum_eq_mul hω3 hM w hd, List.length_cons]
      generalize quadGaussSum ω _ = G
      have hd' : ∀ d : ZMod 3, d ≠ 0 → d = 1 ∨ d = 2 := by decide
      rcases hd' _ hd with h1 | h2
      · rw [h1]
        have h3 : cubeChar ω 1 = ω := pow_one ω
        have h4 : decide ((1 : ZMod 3) = 2) = false := rfl
        rw [h3, h4, Bool.xor_false]
        ring
      · rw [h2]
        have h3 : cubeChar ω 2 = ω ^ 2 := rfl
        have h4 : decide ((2 : ZMod 3) = 2) = true := rfl
        rw [h3, h4, Bool.xor_true]
        cases s
        · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
          linear_combination (-2 * (1 + 2 * ω) ^ c.length * G) * hω
        · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]
          linear_combination (2 * (1 + 2 * ω) ^ c.length * G) * hω

/-- **The elimination is correct.** After `k` steps on the rows of a symmetric matrix in `k`
variables, the signed power of `1 + 2 ω` is the one before times the Gauss sum. -/
theorem iterate_gaussStep_rowList {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) (ZMod 3)), M.IsSymm → ∀ (s : Bool) (c : List Unit),
      (if (gaussStep^[k] (rowList M, s, c)).2.1 then -1 else 1) *
          (1 + 2 * ω) ^ (gaussStep^[k] (rowList M, s, c)).2.2.length =
        (if s then -1 else 1) * (1 + 2 * ω) ^ c.length * quadGaussSum ω M
  | 0, M, _, s, c => by rw [Function.iterate_zero, id, quadGaussSum_zero, mul_one]
  | k + 1, M, hM, s, c => by
    obtain ⟨M', s', c', hM', hstep, hval⟩ := gaussStep_rowList hω hM s c
    rw [Function.iterate_succ_apply, hstep, iterate_gaussStep_rowList hω k M' hM' s' c', hval]

/-- **The Gauss sum of a symmetric matrix from its table.** For a cube root of unity `ω`
(`ω ^ 2 + ω + 1 = 0`), a symmetric matrix `M` over the integers modulo `3` and a table `T` of
numbers below `3` whose entries are those of `M` modulo `3`, the sum of `ω ^ (xᵀ M x)` over all
vectors `x` is `(-1) ^ s * (1 + 2 ω) ^ m` for the sign bit `s` and the number `m` of units that
`gaussThree` gives on the list of the rows of the table. -/
theorem quadGaussSum_eq_gaussThree {ω : R} (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (ZMod 3)} (hM : M.IsSymm) {T : Fin n → Fin n → Fin 3}
    (hT : ∀ i j, ((T i j : ℕ) : ZMod 3) = M i j) :
    quadGaussSum ω M =
      (if (gaussThree (List.ofFn fun i => List.ofFn (T i))).1 then -1 else 1) *
        (1 + 2 * ω) ^ (gaussThree (List.ofFn fun i => List.ofFn (T i))).2.length := by
  have hrows : ((List.ofFn fun i => List.ofFn (T i)).map fun row : List (Fin 3) =>
      row.map fun a : Fin 3 => ((a : ℕ) : ZMod 3)) = rowList M := by
    rw [List.map_ofFn]
    refine congrArg _ (funext fun i => ?_)
    rw [Function.comp_apply, List.map_ofFn]
    exact congrArg _ (funext fun j => hT i j)
  have h := iterate_gaussStep_rowList hω n M hM false []
  rw [gaussThree, List.foldl_const, List.length_ofFn, hrows, h]
  simp

end JonesCounting
