import Canon.Lemmas.LieSuper.Ladder.RungPower
import Canon.Lemmas.LieSuper.ParityOperator

/-!
# The ladder operators from a table of structure constants

Let `g` be a Lie superalgebra with a homogeneous basis `w` indexed by `Fin n` and a form `B`, and
let `x : ℕ → L` be the basis, continued by zero.  If the brackets `[x a, x j]` are combinations
of the `x m` with integer coefficients, listed in a table, and the dual vectors are a common
scalar `δ` times such combinations, then a functional whose values on the tensors `x i ⊗ x j` are
the entries of a matrix of integers has, after `k` applications of the rung operator, the values
`δ ^ k` times the entries of a matrix of integers that a list program computes.  Hence the
coordinates of the ladder operators are given by such a program.  The program is written so that
the kernel can run it.

## Main definitions

* `LieSuperalgebraB.LadderTable.comb`: the combination of a family with the integer coefficients
  of a list of pairs.
* `LieSuperalgebraB.LadderTable.dualTable`: the table of the brackets with the dual vectors.
* `LieSuperalgebraB.LadderTable.rungStep`: the rung operator on matrices of integers.
* `LieSuperalgebraB.LadderTable.ladderCoord`: the coordinates of the ladder operators.

## Main results

* `LieSuperalgebraB.LadderTable.apply_rung_pow`: a functional after a power of the rung operator.
* `LieSuperalgebraB.LadderTable.coord_ladderOp`: the coordinates of the ladder operators from a
  table.
-/

open TensorProduct

namespace LieSuperalgebraB

namespace LadderTable

/-! ### Combinations with integer coefficients -/

section Comb

variable {ι : Type*} {N N₁ : Type*} [AddCommGroup N] [AddCommGroup N₁]

/-- The combination `∑ c • x i` of the members of a family `x`, over the pairs `(i, c)` of a
list of indices with integer coefficients. -/
def comb (x : ι → N) (s : List (ι × ℤ)) : N :=
  (s.map fun e => e.2 • x e.1).sum

/-- The empty combination. -/
@[simp]
theorem comb_nil (x : ι → N) : comb x [] = 0 :=
  rfl

/-- A combination with one more term. -/
@[simp]
theorem comb_cons (x : ι → N) (e : ι × ℤ) (s : List (ι × ℤ)) :
    comb x (e :: s) = e.2 • x e.1 + comb x s := by
  simp [comb]

/-- The combination of two lists put together. -/
@[simp]
theorem comb_append (x : ι → N) (s t : List (ι × ℤ)) :
    comb x (s ++ t) = comb x s + comb x t := by
  simp [comb]

/-- An additive map sends a combination to the combination of the images. -/
theorem map_comb (f : N →+ N₁) (x : ι → N) (s : List (ι × ℤ)) :
    f (comb x s) = comb (fun i => f (x i)) s := by
  induction s with
  | nil => simp
  | cons e s ih => simp [ih]

/-- A combination whose coefficients are multiplied by an integer. -/
theorem comb_map_mul (x : ι → N) (c : ℤ) (s : List (ι × ℤ)) :
    comb x (s.map fun e => (e.1, c * e.2)) = c • comb x s := by
  induction s with
  | nil => simp
  | cons e s ih => simp [ih, mul_smul, smul_add]

/-- A combination without its terms with coefficient zero. -/
theorem comb_filter (x : ι → N) (s : List (ι × ℤ)) : comb x (s.filter (·.2 ≠ 0)) = comb x s := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [List.filter_cons]
    split_ifs with h
    · rw [comb_cons, comb_cons, ih]
    · have h0 : e.2 = 0 := by simpa using h
      rw [ih, comb_cons, h0, zero_smul, zero_add]

end Comb

/-! ### Collecting equal places -/

section Dense

variable {α : Type*} {N : Type*} [AddCommGroup N]

/-- The list `l` with its `k`-th member changed by `f`; a list that is too short is first
continued by the default member `d`. -/
def updAt (d : α) (f : α → α) : List α → ℕ → List α
  | [], 0 => [f d]
  | [], k + 1 => d :: updAt d f [] k
  | a :: l, 0 => f a :: l
  | a :: l, k + 1 => a :: updAt d f l k

/-- The sum of the values `φ m a` of the members `a` of a list at their places `m`, the places
being counted from `o`. -/
def wsum (φ : ℕ → α → N) : ℕ → List α → N
  | _, [] => 0
  | o, a :: l => φ o a + wsum φ (o + 1) l

/-- Changing one member of a list changes the sum of the values by the change of its value. -/
theorem wsum_updAt (φ : ℕ → α → N) (d : α) (hd : ∀ m, φ m d = 0) (f : α → α) (l : List α)
    (o k : ℕ) :
    wsum φ o (updAt d f l k) =
      wsum φ o l + (φ (o + k) (f (l.getD k d)) - φ (o + k) (l.getD k d)) := by
  induction l generalizing o k with
  | nil =>
    induction k generalizing o with
    | zero => simp [updAt, wsum, hd]
    | succ k ih =>
      rw [updAt, wsum, wsum, hd, zero_add, ih (o + 1), Nat.add_assoc, Nat.add_comm 1 k]
      simp [wsum]
  | cons a l ih =>
    cases k with
    | zero =>
      simp only [updAt, wsum, List.getD_cons_zero, Nat.add_zero]
      abel
    | succ k =>
      rw [updAt, wsum, wsum, ih (o + 1) k, List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k,
        add_assoc]

/-- The value of a row of integers: the combination of the members `y j` of a family with the
members of the row as coefficients, the places being counted from `o`. -/
def rowVal (y : ℕ → N) (o : ℕ) (r : List ℤ) : N :=
  wsum (fun j c => c • y j) o r

/-- Adding an integer at one place of a row adds a multiple of one member to its value. -/
theorem rowVal_updAt (y : ℕ → N) (r : List ℤ) (o j : ℕ) (c : ℤ) :
    rowVal y o (updAt 0 (· + c) r j) = rowVal y o r + c • y (o + j) := by
  unfold rowVal
  rw [wsum_updAt _ _ (fun m => zero_smul ℤ (y m)), add_smul, add_sub_cancel_left]

/-- The row of integers that collects a list of coefficients of places. -/
def denseRow (s : List (ℕ × ℤ)) : List ℤ :=
  s.foldl (fun r e => updAt 0 (· + e.2) r e.1) []

/-- The value of the row obtained from a row by adding the coefficients of a list. -/
theorem rowVal_foldl (y : ℕ → N) (s : List (ℕ × ℤ)) (r : List ℤ) :
    rowVal y 0 (s.foldl (fun r e => updAt 0 (· + e.2) r e.1) r) = rowVal y 0 r + comb y s := by
  induction s generalizing r with
  | nil => simp
  | cons e s ih => rw [List.foldl_cons, ih, rowVal_updAt, comb_cons, add_assoc, zero_add]

/-- The value of the row that collects a list of coefficients is the combination of the list. -/
theorem rowVal_denseRow (y : ℕ → N) (s : List (ℕ × ℤ)) : rowVal y 0 (denseRow s) = comb y s := by
  rw [denseRow, rowVal_foldl]
  simp [rowVal, wsum]

end Dense

/-! ### The brackets with the basis vectors and the dual vectors -/

section Bracket

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] {n : ℕ}
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- A sum over `Fin n` as the sum of a list. -/
theorem sum_fin_eq_sum_range {N : Type*} [AddCommMonoid N] (n : ℕ) (F : ℕ → N) :
    ∑ c : Fin n, F c = ((List.range n).map F).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [Fin.sum_univ_castSucc, List.range_succ, ih]

/-- A family indexed by `Fin n`, continued by zero to the natural numbers. -/
def extend (v : Fin n → L) (m : ℕ) : L :=
  if h : m < n then v ⟨m, h⟩ else 0

/-- The continued family at an index below `n`. -/
@[simp]
theorem extend_val (v : Fin n → L) (i : Fin n) : extend v i = v i := by
  simp [extend]

/-- The continued family vanishes from `n` on. -/
theorem extend_of_le (v : Fin n → L) {m : ℕ} (h : n ≤ m) : extend v m = 0 := by
  simp [extend, Nat.not_lt.2 h]

/-- The coordinates of the vectors of a basis, continued by zero. -/
theorem coord_extend (v : Module.Basis (Fin n) K L) (p : Fin n) (a : ℕ) :
    v.coord p (extend v a) = if a = p then 1 else 0 := by
  by_cases ha : a < n
  · have h2 : extend v a = v ⟨a, ha⟩ := extend_val v ⟨a, ha⟩
    rw [h2, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Fin.ext_iff]
  · rw [extend_of_le v (Nat.not_lt.1 ha), map_zero, if_neg]
    exact fun h => ha (h ▸ p.2)

/-- A table of lists cut down to the indices below `n`: the empty list elsewhere. -/
def bounded (n : ℕ) (TB : ℕ → ℕ → List (ℕ × ℤ)) (a j : ℕ) : List (ℕ × ℤ) :=
  if a < n ∧ j < n then TB a j else []

/-- The sum of the coefficients of a list at the index `p`. -/
def coeff (s : List (ℕ × ℤ)) (p : ℕ) : ℤ :=
  (s.map fun e => if e.1 = p then e.2 else 0).sum

/-- The coordinates of a combination of the vectors of a basis are the sums of its
coefficients. -/
theorem coord_comb (v : Module.Basis (Fin n) K L) (p : Fin n) (s : List (ℕ × ℤ)) :
    v.coord p (comb (extend v) s) = (coeff s p : K) := by
  induction s with
  | nil => simp [coeff]
  | cons e s ih =>
    have h : coeff (e :: s) p = (if e.1 = (p : ℕ) then e.2 else 0) + coeff s p := by
      simp [coeff]
    rw [comb_cons, map_add, map_zsmul, ih, coord_extend, h]
    split_ifs <;> simp

/-- The brackets of the vectors of a basis, continued by zero, from a table cut down to the
indices of the basis. -/
theorem bracket_extend (w : Module.Basis (Fin n) K L) (TB : ℕ → ℕ → List (ℕ × ℤ))
    (hB : ∀ a j : Fin n, g.bracket (w a) (w j) = comb (extend w) (TB a j)) (a j : ℕ) :
    g.bracket (extend w a) (extend w j) = comb (extend w) (bounded n TB a j) := by
  by_cases ha : a < n
  · by_cases hj : j < n
    · have h1 := hB ⟨a, ha⟩ ⟨j, hj⟩
      rw [← extend_val w ⟨a, ha⟩, ← extend_val w ⟨j, hj⟩] at h1
      rw [bounded, if_pos ⟨ha, hj⟩]
      exact h1
    · rw [bounded, if_neg fun h => hj h.2, extend_of_le w (Nat.not_lt.1 hj), map_zero, comb_nil]
  · rw [bounded, if_neg fun h => ha h.1, extend_of_le w (Nat.not_lt.1 ha), map_zero,
      LinearMap.zero_apply, comb_nil]

/-- The table of the brackets `[d c, P^|c| (x i)]` with the dual vectors, from the table `TB`
of the brackets of the basis vectors, the list `DL c` of the coefficients of the dual vector
`d c` and the degrees; `odd c` says that the `c`-th basis vector is odd. -/
def dualTable (TB : ℕ → ℕ → List (ℕ × ℤ)) (DL : ℕ → List (ℕ × ℤ)) (odd : ℕ → Bool) (c i : ℕ) :
    List (ℕ × ℤ) :=
  (DL c).flatMap fun e => (TB e.1 i).map fun f =>
    (f.1, (if odd c && odd i then -1 else 1) * (e.2 * f.2))

variable (w : g.HomogeneousBasis (Fin n)) (x : ℕ → L) (δ : K) (TB : ℕ → ℕ → List (ℕ × ℤ))

/-- The brackets with the dual vectors, when the brackets of the `x a` are given by the table
`TB` and the dual vectors are `δ` times the combinations given by the lists `DL c`. -/
theorem bracket_dualVec_parity (DL : ℕ → List (ℕ × ℤ)) (odd : ℕ → Bool)
    (hdeg : ∀ c : Fin n, w.degree c = if odd c then 1 else 0)
    (hmem : ∀ i : ℕ, x i ∈ g.part (if odd i then 1 else 0))
    (hB : ∀ a j : ℕ, g.bracket (x a) (x j) = comb x (TB a j))
    (hDL : ∀ c : Fin n, dualVec B w.basis c = δ • comb x (DL c)) (c : Fin n) (i : ℕ) :
    g.bracket (dualVec B w.basis c) ((g.parityOperator ^ (w.degree c).val) (x i)) =
      δ • comb x (dualTable TB DL odd c i) := by
  have hP : (g.parityOperator ^ (w.degree c).val) (x i) =
      (if odd c && odd i then (-1 : ℤ) else 1) • x i := by
    have h1 : (1 : ZMod 2).val = 1 := rfl
    rw [hdeg]
    cases hc : odd c
    · simp
    · have h := LieSuper.parityOperator_apply_of_mem g.part g.isCompl (hmem i)
      rw [if_pos rfl, h1, pow_one, Bool.true_and, h]
      cases hi : odd i
      · simp
      · simp [h1]
  have hbr : ∀ s : List (ℕ × ℤ), g.bracket (comb x s) (x i) =
      comb (fun a => comb x (TB a i)) s := fun s => by
    have h := map_comb (AddMonoidHom.mk' (fun u => g.bracket u (x i))
      fun u v => by rw [map_add, LinearMap.add_apply]) x s
    simpa [hB] using h
  rw [hP, map_zsmul, hDL, map_smul, LinearMap.smul_apply, hbr, smul_comm]
  congr 1
  unfold dualTable
  induction DL c with
  | nil => simp
  | cons e s ih =>
    simp only [← mul_assoc] at ih ⊢
    rw [List.flatMap_cons, comb_append, comb_cons, smul_add, ih, comb_map_mul, mul_smul]

end Bracket

/-! ### Programs for the kernel -/

section Program

/-- The member of a list at a place, or the default `d`: `List.getD`, written with the recursors of
lists and of numbers, which the kernel reduces quickly. -/
noncomputable def nth {α : Type*} (d : α) (l : List α) : ℕ → α :=
  l.rec (fun _ => d) fun a _ ih k => k.rec a fun k _ => ih k

/-- The program `nth` computes the members of a list. -/
theorem nth_eq_getD {α : Type*} (d : α) (l : List α) (k : ℕ) : nth d l k = l.getD k d := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

/-- The integer `c * v + s`, without the product when `v = 0`. -/
noncomputable def addMul (c v s : ℤ) : ℤ :=
  v.rec (fun n => n.rec s fun _ _ => Int.add (Int.mul c v) s) fun _ => Int.add (Int.mul c v) s

/-- The program `addMul` computes `c * v + s`. -/
theorem addMul_eq (c v s : ℤ) : addMul c v s = c * v + s := by
  rcases v with (_ | n) | n
  · exact (by simp : s = c * 0 + s)
  · rfl
  · rfl

/-- The entry of a matrix of integers, zero outside the matrix. -/
noncomputable def entry (G : List (List ℤ)) (i j : ℕ) : ℤ :=
  nth 0 (nth [] G i) j

/-- The sum of `r` and of the `c * c' * G i j`, over the pairs `(i, c)` of the list `s` and
`(j, c')` of the list `t`. -/
noncomputable def pairSum (G : List (List ℤ)) (s t : List (ℕ × ℤ)) (r : ℤ) : ℤ :=
  s.rec r fun e _ r => t.rec r fun f _ r => addMul (Int.mul e.2 f.2) (entry G e.1 f.1) r

/-- The sum of the values of `pairSum` at the members of two lists at the same places. -/
noncomputable def zipSum (G : List (List ℤ)) (S : List (List (ℕ × ℤ))) : List (List (ℕ × ℤ)) → ℤ :=
  S.rec (fun _ => 0) fun s _ ih T => T.rec 0 fun t T _ => pairSum G s t (ih T)

/-- The matrix with the entries `zipSum G (D i) (T j)`. -/
noncomputable def rungStep (D T : List (List (List (ℕ × ℤ)))) (G : List (List ℤ)) :
    List (List ℤ) :=
  D.map fun S => T.map (zipSum G S)

/-- The values of a function of two numbers below `n`, as a list of lists. -/
def tabulate {α : Type*} (n : ℕ) (f : ℕ → ℕ → α) : List (List α) :=
  (List.range n).map fun a => (List.range n).map (f a)

/-- The matrix with the entry `1` at the place `(i, r)` and zeros elsewhere. -/
def unitMatrix (i r : ℕ) : List (List ℤ) :=
  List.replicate i [] ++ [List.replicate r 0 ++ [1]]

/-- The members of a list that has the default `d` at the first places and ends with `x`. -/
theorem getD_replicate_append {α : Type*} (d x : α) (i a : ℕ) :
    (List.replicate i d ++ [x]).getD a d = if a = i then x else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  rcases lt_trichotomy a i with h | rfl | h
  · simp [h, h.ne]
  · simp
  · simp [h.not_gt, h.ne', Nat.sub_ne_zero_of_lt h]

/-- The entries of `unitMatrix`. -/
theorem entry_unitMatrix (i r a b : ℕ) :
    entry (unitMatrix i r) a b = if a = i ∧ b = r then 1 else 0 := by
  rw [entry, nth_eq_getD, nth_eq_getD, unitMatrix, getD_replicate_append, ite_and]
  split_ifs with ha
  · rw [getD_replicate_append, if_pos ‹_›]
  · rw [getD_replicate_append, if_neg ‹_›]
  · rfl

/-- The members of the lists of `tabulate`. -/
theorem nth_tabulate {α : Type*} (n : ℕ) (f : ℕ → ℕ → α) (d : α) (a j : ℕ) :
    nth d (nth [] (tabulate n f) a) j = if a < n ∧ j < n then f a j else d := by
  rw [nth_eq_getD, nth_eq_getD, tabulate]
  by_cases ha : a < n
  · by_cases hj : j < n
    · simp [ha, hj]
    · simp [ha, hj]
  · simp [ha]

/-- The matrix `rungStep` of two tabulated families of lists. -/
theorem rungStep_tabulate (n : ℕ) (f h : ℕ → ℕ → List (ℕ × ℤ)) (G : List (List ℤ)) :
    rungStep (tabulate n f) (tabulate n h) G = tabulate n fun i j =>
      zipSum G ((List.range n).map (f i)) ((List.range n).map (h j)) := by
  simp [rungStep, tabulate, Function.comp_def]

end Program

/-! ### The rung operator on matrices of integers -/

section Functional

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] {n : ℕ}
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {x : ℕ → L} {Φ : L ⊗[K] L →ₗ[K] K}
  {c : K} {G : List (List ℤ)}

/-- The value of a functional on the tensor product of two combinations, when its values on the
tensors of the members of the family are multiples of the entries of a matrix. -/
theorem mul_pairSum (hΦ : ∀ i j : ℕ, Φ (x i ⊗ₜ[K] x j) = c * entry G i j) (s t : List (ℕ × ℤ))
    (r : ℤ) : c * (pairSum G s t r : K) = Φ (comb x s ⊗ₜ[K] comb x t) + c * r := by
  induction s with
  | nil => simp [pairSum]
  | cons e s ih =>
    have h : ∀ (t : List (ℕ × ℤ)) (r : ℤ),
        c * ((t.rec r fun f _ r => addMul (Int.mul e.2 f.2) (entry G e.1 f.1) r : ℤ) : K) =
          Φ ((e.2 • x e.1) ⊗ₜ[K] comb x t) + c * r := by
      intro t r
      induction t with
      | nil => simp
      | cons f t ih =>
        refine (congrArg (fun m : ℤ => c * (m : K)) (addMul_eq _ _ _)).trans ?_
        have h1 : ((Int.mul e.2 f.2 : ℤ) : K) = e.2 * f.2 := Int.cast_mul _ _
        rw [Int.cast_add, Int.cast_mul, mul_add, ih, h1, comb_cons, tmul_add, map_add,
          ← Int.cast_smul_eq_zsmul K f.2, ← Int.cast_smul_eq_zsmul K e.2, smul_tmul_smul, map_smul,
          hΦ, smul_eq_mul]
        ring
    refine (h t (pairSum G s t r)).trans ?_
    rw [ih, comb_cons, add_tmul, map_add, add_assoc]

/-- The value of `zipSum` at two families of lists. -/
theorem mul_zipSum (hΦ : ∀ i j : ℕ, Φ (x i ⊗ₜ[K] x j) = c * entry G i j)
    (f h : ℕ → List (ℕ × ℤ)) (l : List ℕ) : c * (zipSum G (l.map f) (l.map h) : K) =
      (l.map fun a => Φ (comb x (f a) ⊗ₜ[K] comb x (h a))).sum := by
  induction l with
  | nil => simp [zipSum]
  | cons a l ih =>
    refine (mul_pairSum hΦ (f a) (h a) (zipSum G (l.map f) (l.map h))).trans ?_
    rw [ih, List.map_cons, List.sum_cons]

/-- **A functional after the rung operator.** If the values of a functional on the tensors of the
vectors of a basis are multiples of the entries of a matrix, then its values after the rung
operator are multiples of the entries of the matrix `rungStep`. -/
theorem apply_rung (w : g.HomogeneousBasis (Fin n)) {δ : K} {TB TD : ℕ → ℕ → List (ℕ × ℤ)}
    (hB : ∀ (c : Fin n) (j : ℕ), g.bracket (w.basis c) (extend w.basis j) =
      comb (extend w.basis) (TB c j))
    (hD : ∀ (c : Fin n) (i : ℕ), g.bracket (dualVec B w.basis c)
      ((g.parityOperator ^ (w.degree c).val) (extend w.basis i)) =
        δ • comb (extend w.basis) (TD c i))
    (hΦ : ∀ i j : ℕ, Φ (extend w.basis i ⊗ₜ[K] extend w.basis j) = c * entry G i j) (i j : ℕ) :
    Φ (rung g B w (extend w.basis i ⊗ₜ[K] extend w.basis j)) = c * δ *
      entry (rungStep (tabulate n fun i a => TD a i) (tabulate n fun j a => TB a j) G) i j := by
  rw [rungStep_tabulate, entry, nth_tabulate]
  by_cases hi : i < n
  · by_cases hj : j < n
    · rw [if_pos ⟨hi, hj⟩, mul_right_comm, mul_zipSum hΦ, rung, LinearMap.sum_apply, map_sum,
        ← sum_fin_eq_sum_range n (fun a => Φ (comb (extend w.basis) (TD a i) ⊗ₜ[K]
          comb (extend w.basis) (TB a j))), Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [TensorProduct.map_tmul, LinearMap.comp_apply, hB, hD, ← smul_tmul', map_smul, smul_eq_mul,
        mul_comm]
    · rw [if_neg fun h => hj h.2, extend_of_le w.basis (Nat.not_lt.1 hj), tmul_zero, map_zero,
        map_zero, Int.cast_zero, mul_zero]
  · rw [if_neg fun h => hi h.1, extend_of_le w.basis (Nat.not_lt.1 hi), zero_tmul, map_zero,
      map_zero, Int.cast_zero, mul_zero]

/-- A functional after a power of the rung operator. -/
theorem apply_rung_pow (w : g.HomogeneousBasis (Fin n)) {δ : K} {TB TD : ℕ → ℕ → List (ℕ × ℤ)}
    (hB : ∀ (c : Fin n) (j : ℕ), g.bracket (w.basis c) (extend w.basis j) =
      comb (extend w.basis) (TB c j))
    (hD : ∀ (c : Fin n) (i : ℕ), g.bracket (dualVec B w.basis c)
      ((g.parityOperator ^ (w.degree c).val) (extend w.basis i)) =
        δ • comb (extend w.basis) (TD c i))
    (hΦ : ∀ i j : ℕ, Φ (extend w.basis i ⊗ₜ[K] extend w.basis j) = c * entry G i j) (k i j : ℕ) :
    Φ ((rung g B w ^ k) (extend w.basis i ⊗ₜ[K] extend w.basis j)) = c * δ ^ k *
      entry ((rungStep (tabulate n fun i a => TD a i) (tabulate n fun j a => TB a j))^[k] G)
        i j := by
  induction k generalizing Φ c G with
  | zero => simp [hΦ]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply, pow_succ', ← mul_assoc]
    exact ih (Φ := Φ ∘ₗ rung g B w) (apply_rung w hB hD hΦ)

end Functional

/-! ### The ladder operators from a table -/

section Ladder

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] {n : ℕ}
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The lists at two places of a list of lists. -/
noncomputable def look (C : List (List (List (ℕ × ℤ)))) (a j : ℕ) : List (ℕ × ℤ) :=
  nth [] (nth [] C a) j

/-- The lists of a tabulated table are those of the table cut down to the indices below `n`. -/
theorem look_tabulate (TB : ℕ → ℕ → List (ℕ × ℤ)) : look (tabulate n TB) = bounded n TB :=
  funext fun a => funext fun j => nth_tabulate n TB [] a j

/-- The coordinate `r` of the ladder operator with `k` rungs of `ad (x z)` at `x q`, up to the
factor `(-1) ^ (k + 1) * δ ^ k`: from the table `TB` of the brackets of the basis vectors, the
lists `DL` of the coefficients of the dual vectors and the degrees. -/
noncomputable def ladderCoord (n : ℕ) (TB : ℕ → ℕ → List (ℕ × ℤ)) (DL : ℕ → List (ℕ × ℤ))
    (odd : ℕ → Bool) (k z q r : ℕ) : ℤ :=
  let T := look (tabulate n TB)
  ((List.range n).map fun i => ((T z i).map fun e => Int.mul (cond (odd e.1) (-e.2) e.2)
    (entry ((rungStep (tabulate n fun i a => dualTable T DL odd a i)
      (tabulate n fun j a => T a j))^[k] (unitMatrix i r)) e.1 q)).sum).sum

/-- **The ladder operator from a table.** Let `w` be a homogeneous basis of a metrized Lie
superalgebra, indexed by `Fin n`, whose brackets are the integer combinations of a table `TB`
and whose dual vectors are `δ` times the integer combinations of the lists `DL`. Then the
coordinate `r` of the ladder operator with `k` rungs of `ad (w z)`, for an even basis vector `w z`,
at a basis vector `w q` is `(-1) ^ (k + 1) * δ ^ k` times the integer `ladderCoord`. -/
theorem coord_ladderOp (h : g.IsMetrized B) (w : g.HomogeneousBasis (Fin n)) (odd : ℕ → Bool)
    (hdeg : ∀ c : Fin n, w.degree c = if odd c then 1 else 0)
    (TB : ℕ → ℕ → List (ℕ × ℤ))
    (hB : ∀ a j : Fin n, g.bracket (w.basis a) (w.basis j) = comb (extend w.basis) (TB a j))
    (DL : ℕ → List (ℕ × ℤ)) (δ : K)
    (hDL : ∀ c : Fin n, dualVec B w.basis c = δ • comb (extend w.basis) (DL c))
    (k : ℕ) (z q r : Fin n) (hz : odd z = false) :
    w.basis.coord r (ladderOp g B w k (g.bracket (w.basis z)) (w.basis q)) =
      (-1 : K) ^ (k + 1) * δ ^ k * (ladderCoord n TB DL odd k z q r : K) := by
  have hB' := bracket_extend w.basis TB hB
  have hmem : ∀ i : ℕ, extend w.basis i ∈ g.part (if odd i then 1 else 0) := by
    intro i
    by_cases hi : i < n
    · have h1 := w.mem_part ⟨i, hi⟩
      rw [hdeg] at h1
      rw [← extend_val w.basis ⟨i, hi⟩] at h1
      exact h1
    · rw [extend_of_le w.basis (Nat.not_lt.1 hi)]
      exact Submodule.zero_mem _
  have hBc : ∀ (c : Fin n) (j : ℕ), g.bracket (w.basis c) (extend w.basis j) =
      comb (extend w.basis) (bounded n TB c j) := by
    intro c j
    rw [← extend_val w.basis c]
    exact hB' c j
  have hD := bracket_dualVec_parity w (extend w.basis) δ (bounded n TB) DL odd hdeg hmem hB' hDL
  have hzm : w.basis z ∈ g.part 0 := by
    have h1 := w.mem_part z
    rwa [hdeg, hz] at h1
  let Φ (i : Fin n) : L ⊗[K] L →ₗ[K] K :=
    (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (w.basis.coord i) (w.basis.coord r)
  have hΦ (i : Fin n) (a b : ℕ) : Φ i (extend w.basis a ⊗ₜ[K] extend w.basis b) =
      1 * entry (unitMatrix i r) a b := by
    change w.basis.coord i (extend w.basis a) • w.basis.coord r (extend w.basis b) = _
    rw [coord_extend, coord_extend, entry_unitMatrix, one_mul, ite_and]
    split_ifs <;> simp
  have hpow (i : Fin n) (a : ℕ) := apply_rung_pow w hBc hD (hΦ i) k a q
  rw [ladderOp_eq_sum_rung h w k hzm (w.basis q), map_smul, map_sum, mul_assoc, smul_eq_mul]
  congr 1
  have h1 (p : Fin n) (t : L ⊗[K] L) : w.basis.coord r (TensorProduct.lid K L (TensorProduct.map
      (w.basis.coord p ∘ₗ g.bracket (w.basis z)) LinearMap.id t)) =
      ∑ i, w.basis.coord p (g.bracket (w.basis z) (w.basis i)) * Φ i t := by
    induction t with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht', mul_add, Finset.sum_add_distrib]
    | tmul a b =>
      change w.basis.coord r (w.basis.coord p (g.bracket (w.basis z) a) • b) =
        ∑ i, _ * (w.basis.coord i a * w.basis.coord r b)
      conv_lhs => rw [← w.basis.sum_repr a]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Module.Basis.coord_apply w.basis i]; ring
  have h2 (F : ℕ → K) (hF : ∀ a, n ≤ a → F a = 0) (s : List (ℕ × ℤ)) :
      ∑ p : Fin n, (-1 : K) ^ (w.degree p).val * (w.basis.coord p (comb (extend w.basis) s) * F p) =
        (s.map fun e => ((cond (odd e.1) (-e.2) e.2 : ℤ) : K) * F e.1).sum := by
    induction s with
    | nil => simp
    | cons e s ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      simp only [comb_cons, map_add, add_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      simp only [← Int.cast_smul_eq_zsmul K, map_smul, coord_extend, smul_eq_mul]
      by_cases he : e.1 < n
      · rw [Finset.sum_eq_single ⟨e.1, he⟩ (fun p _ hp => by
          rw [if_neg fun h => hp (Fin.ext h.symm), mul_zero, zero_mul, mul_zero])
          fun h => absurd (Finset.mem_univ _) h, if_pos rfl, hdeg]
        have h4 : (1 : ZMod 2).val = 1 := rfl
        cases odd e.1 <;> simp [h4]
      · rw [hF _ (Nat.not_lt.1 he), mul_zero]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [if_neg fun h : e.1 = (p : ℕ) => he (h ▸ p.2), mul_zero, zero_mul, mul_zero]
  simp only [map_smul, h1, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ladderCoord, look_tabulate, Int.cast_list_sum, List.map_map,
    ← sum_fin_eq_sum_range n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 (a : ℕ) := hpow i a
  simp only [extend_val, one_mul] at h3
  have h4 := h2 (fun a => Φ i ((rung g B w ^ k) (extend w.basis a ⊗ₜ[K] w.basis q)))
    (fun a ha => by rw [extend_of_le w.basis ha, zero_tmul, map_zero, map_zero]) (bounded n TB z i)
  rw [← hBc z i] at h4
  simp only [extend_val, h3] at h4
  rw [h4, Function.comp_apply, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  rw [Function.comp_apply, mul_left_comm]
  exact congrArg _ (Int.cast_mul _ _).symm

end Ladder

end LadderTable

end LieSuperalgebraB
