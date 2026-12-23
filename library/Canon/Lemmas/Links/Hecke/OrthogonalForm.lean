/-
Operators in orthogonal form on fillings of a set of cells.
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

/-!
# Operators in orthogonal form

Let `D` be a set of cells with an integer `c d`, the content, for each cell `d`, and let `P` be a
finite family of fillings of `D` by the numbers `0, …, n - 1`.  For two functions `A` and `B` on the
integers the operator `E i` in orthogonal form sends the basis vector of a filling `t` to
`A m • t + B m • t'`, where `m` is the difference of the contents of the cells with the numbers `i`
and `i + 1` and `t'` is `t` with these two numbers exchanged.  This file shows that the operators
`E i` satisfy the relations of the idempotent generators of a Hecke algebra, if `A` and `B` satisfy
the identities of Young's orthogonal form for the differences of contents that occur in `P`, and if
`B m` vanishes whenever `t'` is not in `P`.
-/

namespace Published.Hecke.OrthogonalForm

variable {K D P : Type*} [Field K] {n : ℕ}

/-- The filling with the numbers `i` and `i + 1` exchanged. -/
def exchange (i : Fin (n - 1)) (t : D ≃ Fin n) : D ≃ Fin n :=
  t.trans (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩)

/-- The difference of the contents of the cells with the numbers `i` and `i + 1`. -/
def difference (c : D → ℤ) (i : Fin (n - 1)) (t : D ≃ Fin n) : ℤ :=
  c (t.symm ⟨i, by omega⟩) - c (t.symm ⟨i + 1, by omega⟩)

/-- The operator `E i` in orthogonal form, on functions on all fillings. -/
def operator (c : D → ℤ) (A B : ℤ → K) (i : Fin (n - 1)) (f : (D ≃ Fin n) → K) :
    (D ≃ Fin n) → K :=
  fun t => A (difference c i t) * f t + B (difference c i t) * f (exchange i t)

theorem exchange_exchange (i : Fin (n - 1)) (t : D ≃ Fin n) : exchange i (exchange i t) = t := by
  ext d
  simp [exchange]

theorem exchange_ne (i : Fin (n - 1)) (t : D ≃ Fin n) : exchange i t ≠ t := by
  intro h
  have := congrArg (fun u : D ≃ Fin n => u (t.symm ⟨i, by omega⟩)) h
  simp [exchange] at this

theorem exchange_apply_val (i : Fin (n - 1)) (t : D ≃ Fin n) (d : D) :
    (exchange i t d : ℕ) =
      if (t d : ℕ) = i then (i : ℕ) + 1 else if (t d : ℕ) = i + 1 then (i : ℕ) else t d := by
  simp only [exchange, Equiv.trans_apply, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

theorem exchange_comm {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) (t : D ≃ Fin n) :
    exchange i (exchange j t) = exchange j (exchange i t) := by
  ext d
  simp only [exchange_apply_val]
  split_ifs <;> omega

theorem exchange_braid {i j : Fin (n - 1)} (h : j.val = i.val + 1) (t : D ≃ Fin n) :
    exchange i (exchange j (exchange i t)) = exchange j (exchange i (exchange j t)) := by
  have key {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
      Equiv.swap x y * Equiv.swap y z * Equiv.swap x y =
        Equiv.swap y z * Equiv.swap x y * Equiv.swap y z := by
    rw [Equiv.swap_mul_swap_mul_swap hxy hxz, Equiv.swap_comm x y, Equiv.swap_comm y z,
      Equiv.swap_mul_swap_mul_swap hyz.symm hxz.symm, Equiv.swap_comm]
  obtain ⟨j, hj⟩ := j
  obtain rfl : j = i + 1 := h
  refine Equiv.ext fun d => DFunLike.congr_fun (key (x := ⟨i, by omega⟩) (y := ⟨i + 1, by omega⟩)
    (z := ⟨i + 1 + 1, by omega⟩) ?_ ?_ ?_) (t d) <;> (simp [Fin.ext_iff]; try omega)

theorem difference_exchange (c : D → ℤ) (i : Fin (n - 1)) (t : D ≃ Fin n) :
    difference c i (exchange i t) = -difference c i t := by
  simp [difference, exchange]

/-- Exchanging two numbers does not move the cells of the other ones. -/
theorem symm_exchange_of_ne {i : Fin (n - 1)} (t : D ≃ Fin n) {m : Fin n} (h : m.val ≠ i.val)
    (h' : m.val ≠ i.val + 1) : (exchange i t).symm m = t.symm m := by
  simp only [exchange, Equiv.symm_trans_apply, Equiv.symm_swap]
  rw [Equiv.swap_apply_of_ne_of_ne (fun e => h (congrArg Fin.val e)) fun e =>
    h' (congrArg Fin.val e)]

variable [DecidableEq (D ≃ Fin n)] [DecidableEq P]

/-- The matrix of the operator `E i` in orthogonal form on the span of a family of fillings. -/
def matrix (c : D → ℤ) (A B : ℤ → K) (ι : P → (D ≃ Fin n)) (i : Fin (n - 1)) : Matrix P P K :=
  fun s t => if s = t then A (difference c i (ι t)) else
    if ι s = exchange i (ι t) then B (difference c i (ι t)) else 0

variable [Fintype P] {c : D → ℤ} {A B : ℤ → K} {ι : P → (D ≃ Fin n)}

open Matrix in
/-- The matrix acts on functions on the family as the operator does on their extensions by zero. -/
theorem extend_mulVec (hι : ι.Injective) (hB : ∀ m, B (-m) = B m)
    (hP : ∀ i x, exchange i (ι x) ∉ Set.range ι → B (difference c i (ι x)) = 0) (i : Fin (n - 1))
    (v : P → K) :
    Function.extend ι (matrix c A B ι i *ᵥ v) 0 = operator c A B i (Function.extend ι v 0) := by
  funext t
  by_cases ht : t ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := ht
    have h (y : P) : matrix c A B ι i x y * v y =
        (if x = y then A (difference c i (ι x)) * v x else 0) +
          if exchange i (ι x) = ι y then B (difference c i (ι x)) * v y else 0 := by
      unfold matrix
      by_cases hxy : x = y
      · subst hxy
        simp [exchange_ne]
      · by_cases h' : exchange i (ι x) = ι y
        · rw [if_neg hxy, if_neg hxy, if_pos h', if_pos (by rw [← h', exchange_exchange]), ← h',
            difference_exchange, hB, zero_add]
        · rw [if_neg hxy, if_neg hxy, if_neg h', if_neg, zero_mul, zero_add]
          rintro h
          exact h' (by rw [h, exchange_exchange])
    rw [hι.extend_apply, operator, hι.extend_apply, mulVec, dotProduct, Finset.sum_congr rfl
      fun y _ => h y, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ x)]
    congr 1
    by_cases hx : exchange i (ι x) ∈ Set.range ι
    · obtain ⟨z, hz⟩ := hx
      simp [← hz, hι.extend_apply, hι.eq_iff]
    · rw [hP i x hx, zero_mul]
      simp
  · rw [Function.extend_apply' _ _ _ ht, operator, Function.extend_apply' _ _ _ ht]
    by_cases h : exchange i t ∈ Set.range ι
    · obtain ⟨x, hx⟩ := h
      have := hP i x (by rwa [hx, exchange_exchange])
      rw [hx, difference_exchange, hB] at this
      simp [this]
    · simp [Function.extend_apply' _ _ _ h]

open Matrix in
/-- The operators in orthogonal form are idempotent. -/
theorem matrix_mul_self (hι : ι.Injective) (hB : ∀ m, B (-m) = B m)
    (hP : ∀ i x, exchange i (ι x) ∉ Set.range ι → B (difference c i (ι x)) = 0) (i : Fin (n - 1))
    (h1 : ∀ x, A (difference c i (ι x)) + A (-difference c i (ι x)) = 1)
    (h2 : ∀ x, B (difference c i (ι x)) ^ 2 =
      A (difference c i (ι x)) * A (-difference c i (ι x))) :
    matrix c A B ι i * matrix c A B ι i = matrix c A B ι i := by
  refine Matrix.ext_iff_mulVec.2 fun v => funext fun x => ?_
  rw [← mulVec_mulVec, ← hι.extend_apply (_ *ᵥ (_ *ᵥ v)) 0 x, ← hι.extend_apply (_ *ᵥ v) 0 x]
  simp only [extend_mulVec hι hB hP, operator, exchange_exchange, difference_exchange, hB]
  linear_combination (A (difference c i (ι x)) * Function.extend ι v 0 (ι x) +
    B (difference c i (ι x)) * Function.extend ι v 0 (exchange i (ι x))) * h1 x +
    Function.extend ι v 0 (ι x) * h2 x

open Matrix in
/-- The operators in orthogonal form commute if their numbers are not neighbours. -/
theorem matrix_comm (hι : ι.Injective) (hB : ∀ m, B (-m) = B m)
    (hP : ∀ i x, exchange i (ι x) ∉ Set.range ι → B (difference c i (ι x)) = 0)
    {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    matrix c A B ι i * matrix c A B ι j = matrix c A B ι j * matrix c A B ι i := by
  have hi (t : D ≃ Fin n) : difference c i (exchange j t) = difference c i t := by
    rw [difference, symm_exchange_of_ne, symm_exchange_of_ne, difference] <;> simp <;> omega
  have hj (t : D ≃ Fin n) : difference c j (exchange i t) = difference c j t := by
    rw [difference, symm_exchange_of_ne, symm_exchange_of_ne, difference] <;> simp <;> omega
  refine Matrix.ext_iff_mulVec.2 fun v => funext fun x => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← hι.extend_apply (_ *ᵥ (_ *ᵥ v)) 0 x,
    ← hι.extend_apply (matrix c A B ι j *ᵥ _) 0 x]
  simp only [extend_mulVec hι hB hP, operator, hi, hj, exchange_comm h]
  ring

open Matrix in
/-- The operators in orthogonal form of two neighbouring numbers satisfy the relation of the
idempotent generators of the Hecke algebra. -/
theorem matrix_braid (hι : ι.Injective) (hB : ∀ m, B (-m) = B m)
    (hP : ∀ i x, exchange i (ι x) ∉ Set.range ι → B (difference c i (ι x)) = 0) (κ : K)
    {i j : Fin (n - 1)} (h : j.val = i.val + 1)
    (h2 : ∀ i x, B (difference c i (ι x)) ^ 2 =
      A (difference c i (ι x)) * A (-difference c i (ι x)))
    (h3 : ∀ x, let d := difference c i (ι x); let e := difference c j (ι x);
      A d * A e + A (-d) * A (d + e) = κ + A e * A (d + e) ∧
        A d * A e + A (-e) * A (d + e) = κ + A d * A (d + e)) :
    matrix c A B ι i * matrix c A B ι j * matrix c A B ι i - κ • matrix c A B ι i =
      matrix c A B ι j * matrix c A B ι i * matrix c A B ι j - κ • matrix c A B ι j := by
  obtain ⟨j, hj⟩ := j
  obtain rfl : j = i + 1 := h
  have hi (t : D ≃ Fin n) : difference c i (exchange ⟨i + 1, hj⟩ t) =
      difference c i t + difference c ⟨i + 1, hj⟩ t := by
    rw [difference, symm_exchange_of_ne] <;> simp [exchange, difference]; omega
  have hi' (t : D ≃ Fin n) : difference c ⟨i + 1, hj⟩ (exchange i t) =
      difference c i t + difference c ⟨i + 1, hj⟩ t := by
    rw [difference, symm_exchange_of_ne (m := ⟨i + 1 + 1, _⟩)] <;> simp [exchange, difference]
    omega
  refine Matrix.ext_iff_mulVec.2 fun v => funext fun x => ?_
  have key (i : Fin (n - 1)) (w : P → K) : (matrix c A B ι i *ᵥ w) x =
      operator c A B i (Function.extend ι w 0) (ι x) := by
    rw [← extend_mulVec hι hB hP, hι.extend_apply]
  obtain ⟨h3, h3'⟩ := h3 x
  simp only [sub_mulVec, smul_mulVec, ← mulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    key, extend_mulVec hι hB hP, operator, hi, hi', difference_exchange, exchange_exchange, hB,
    neg_add_cancel_left, add_neg_cancel_right, exchange_braid (i := i) (j := ⟨i + 1, hj⟩) rfl]
  linear_combination
    (A (difference c i (ι x)) * Function.extend ι v 0 (ι x) +
      B (difference c i (ι x)) * Function.extend ι v 0 (exchange i (ι x))) * h3 -
    (A (difference c ⟨i + 1, hj⟩ (ι x)) * Function.extend ι v 0 (ι x) +
      B (difference c ⟨i + 1, hj⟩ (ι x)) *
        Function.extend ι v 0 (exchange ⟨i + 1, hj⟩ (ι x))) * h3' +
    A (difference c i (ι x) + difference c ⟨i + 1, hj⟩ (ι x)) * Function.extend ι v 0 (ι x) *
      (h2 i x - h2 ⟨i + 1, hj⟩ x)

end Published.Hecke.OrthogonalForm
