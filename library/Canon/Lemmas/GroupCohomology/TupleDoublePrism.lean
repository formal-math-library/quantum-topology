/-
The double prism of a function on tuples: the prisms between three tuples add up, up to a
coboundary.
-/
import Canon.Lemmas.GroupCohomology.TuplePrism

/-!
# The double prism identity for functions on tuples

The prism of a function on tuples between two tuples `x` and `y` is the chain homotopy between
the two tuples (`groupCohomology.tuplePrism`).  For three tuples `x`, `y`, `z` the prisms from
`x` to `y` and from `y` to `z` add up to the prism from `x` to `z` up to a coboundary: the three
prisms bound the double prism, whose simplices are the tuples
`(x₀, …, x_i, y_i, …, y_j, z_j, …, z_{m-1})` with `i ≤ j`.  This is the combinatorial identity
behind the composition of homotopies of classifying maps.

## Main definitions

* `groupCohomology.tupleDoublePrism F x y z`: the double prism of a function `F` on
  `(m + 2)`-tuples between three `m`-tuples.

## Main results

* `groupCohomology.tupleDoublePrism_tupleCoboundary_sub_sum`: the double prism identity.
* `groupCohomology.tuplePrism_add_sub_eq_neg_sum`: for a function with vanishing coboundary the
  prisms between three tuples add up, up to the double prisms of the faces.
-/

namespace groupCohomology

variable {α : Type*} {A : Type*} [AddCommGroup A]

/-- The double prism of a function `F` on `(m + 2)`-tuples between three `m`-tuples `x`, `y`
and `z`: the sum over `i ≤ j < m` of
`(-1) ^ (i + j) • F (x₀, …, x_i, y_i, …, y_j, z_j, …, z_{m-1})`.  It is given by recursion on
`m`: it vanishes for `m = 0`, and the double prism between `(p, x)`, `(q, y)` and `(r, z)` is
the prism of `F (p, ·)` between `(q, y)` and `(r, z)`, the terms with `i = 0`, plus the double
prism of `F (p, ·)` between `x`, `y` and `z`. -/
def tupleDoublePrism : ∀ {m : ℕ}, ((Fin (m + 2) → α) → A) →
    (Fin m → α) → (Fin m → α) → (Fin m → α) → A
  | 0, _, _, _, _ => 0
  | _ + 1, F, x, y, z =>
    tuplePrism (fun w => F (Fin.cons (x 0) w)) y z +
      tupleDoublePrism (fun w => F (Fin.cons (x 0) w)) (Fin.tail x) (Fin.tail y) (Fin.tail z)

/-- The double prism between tuples of length `0` vanishes. -/
@[simp]
theorem tupleDoublePrism_zero (F : (Fin 2 → α) → A) (x y z : Fin 0 → α) :
    tupleDoublePrism F x y z = 0 :=
  rfl

/-- The recursion of the double prism. -/
theorem tupleDoublePrism_succ {m : ℕ} (F : (Fin (m + 3) → α) → A) (x y z : Fin (m + 1) → α) :
    tupleDoublePrism F x y z =
      tuplePrism (fun w => F (Fin.cons (x 0) w)) y z +
        tupleDoublePrism (fun w => F (Fin.cons (x 0) w)) (Fin.tail x) (Fin.tail y)
          (Fin.tail z) :=
  rfl

/-- The double prism is additive in the function: the double prism of a difference. -/
theorem tupleDoublePrism_sub : ∀ {m : ℕ} (F F' : (Fin (m + 2) → α) → A) (x y z : Fin m → α),
    tupleDoublePrism (fun w => F w - F' w) x y z =
      tupleDoublePrism F x y z - tupleDoublePrism F' x y z
  | 0, _, _, _, _, _ => (sub_zero _).symm
  | m + 1, F, F', x, y, z => by
    rw [tupleDoublePrism_succ, tupleDoublePrism_succ, tupleDoublePrism_succ,
      tuplePrism_sub (fun w => F (Fin.cons (x 0) w)) fun w => F' (Fin.cons (x 0) w),
      tupleDoublePrism_sub (fun w => F (Fin.cons (x 0) w)) fun w => F' (Fin.cons (x 0) w)]
    abel

/-- The double prism of the zero function vanishes. -/
theorem tupleDoublePrism_zero_fun : ∀ {m : ℕ} (x y z : Fin m → α),
    tupleDoublePrism (fun _ : Fin (m + 2) → α => (0 : A)) x y z = 0
  | 0, _, _, _ => rfl
  | m + 1, x, y, z => by
    rw [tupleDoublePrism_succ, tuplePrism_zero_fun, tupleDoublePrism_zero_fun, add_zero]

/-- The double prism is natural in the entries: if `F (φ ∘ w) = F' w` for all tuples `w`, the
double prism of `F` between `φ ∘ x`, `φ ∘ y` and `φ ∘ z` is the double prism of `F'` between
`x`, `y` and `z`. -/
theorem tupleDoublePrism_comp {β : Type*} (φ : α → β) : ∀ {m : ℕ} {F : (Fin (m + 2) → β) → A}
    {F' : (Fin (m + 2) → α) → A} (_ : ∀ w, F (φ ∘ w) = F' w) (x y z : Fin m → α),
    tupleDoublePrism F (φ ∘ x) (φ ∘ y) (φ ∘ z) = tupleDoublePrism F' x y z
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, F, F', h, x, y, z => by
    have h' : ∀ w : Fin (m + 2) → α,
        F (Fin.cons ((φ ∘ x) 0) (φ ∘ w)) = F' (Fin.cons (x 0) w) := fun w => by
      rw [← h, Fin.comp_cons]
      rfl
    rw [tupleDoublePrism_succ, tupleDoublePrism_succ, tuplePrism_comp φ h' y z]
    exact congrArg _ (tupleDoublePrism_comp φ h' (Fin.tail x) (Fin.tail y) (Fin.tail z))

/-- **The double prism identity.**  For a function `F` on `(n + 2)`-tuples and three
`(n + 1)`-tuples `x`, `y` and `z`, the double prism of the coboundary of `F` between the three
tuples, minus the alternating sum of the double prisms of `F` between the tuples with one entry
left out, is the sum of the prisms of `F` from `x` to `y` and from `y` to `z` minus the prism
from `x` to `z`. -/
theorem tupleDoublePrism_tupleCoboundary_sub_sum : ∀ (n : ℕ) (F : (Fin (n + 2) → α) → A)
    (x y z : Fin (n + 1) → α),
    tupleDoublePrism (tupleCoboundary F) x y z -
        ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) •
          tupleDoublePrism F (x ∘ k.succAbove) (y ∘ k.succAbove) (z ∘ k.succAbove) =
      tuplePrism F x y + tuplePrism F y z - tuplePrism F x z
  | 0, F, x, y, z => by
    have e0 : (Fin.cons (x 0) (Fin.cons (y 0) z) : Fin 3 → α) ∘ (0 : Fin 3).succAbove =
        Fin.cons (y 0) z := by
      funext i
      fin_cases i <;> rfl
    have e1 : (Fin.cons (x 0) (Fin.cons (y 0) z) : Fin 3 → α) ∘ (1 : Fin 3).succAbove =
        Fin.cons (x 0) z := by
      funext i
      fin_cases i <;> rfl
    have e2 : (Fin.cons (x 0) (Fin.cons (y 0) z) : Fin 3 → α) ∘ (2 : Fin 3).succAbove =
        Fin.cons (x 0) y := by
      funext i
      fin_cases i <;> rfl
    rw [tupleDoublePrism_succ, tupleDoublePrism_zero, add_zero, tuplePrism_succ, tuplePrism_zero,
      sub_zero, Fin.sum_univ_one, tupleDoublePrism_zero, smul_zero, sub_zero, tuplePrism_succ,
      tuplePrism_zero, sub_zero, tuplePrism_succ F y z, tuplePrism_zero, sub_zero,
      tuplePrism_succ F x z, tuplePrism_zero, sub_zero, tupleCoboundary, Fin.sum_univ_three,
      e0, e1, e2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
      even_two, Even.neg_pow, one_pow]
    abel
  | n + 1, F, x, y, z => by
    have cone : (fun w : Fin (n + 3) → α => tupleCoboundary F (Fin.cons (x 0) w)) =
        fun w => F w - tupleCoboundary (fun v => F (Fin.cons (x 0) v)) w :=
      funext fun w => eq_sub_of_add_eq' (tupleCoboundary_cons_add F (x 0) w)
    have ih := tupleDoublePrism_tupleCoboundary_sub_sum n (fun v => F (Fin.cons (x 0) v))
      (Fin.tail x) (Fin.tail y) (Fin.tail z)
    have hp := tuplePrism_tupleCoboundary_add_sum (n + 1) (fun v => F (Fin.cons (x 0) v)) y z
    -- the double prism of the coboundary
    have e1 : tupleDoublePrism (tupleCoboundary F) x y z =
        tuplePrism F y z - tuplePrism (tupleCoboundary fun v => F (Fin.cons (x 0) v)) y z +
          (tupleDoublePrism F (Fin.tail x) (Fin.tail y) (Fin.tail z) -
            tupleDoublePrism (tupleCoboundary fun v => F (Fin.cons (x 0) v)) (Fin.tail x)
              (Fin.tail y) (Fin.tail z)) := by
      rw [tupleDoublePrism_succ, cone, tuplePrism_sub, tupleDoublePrism_sub]
    -- the faces other than the first
    have e2 : ∀ k : Fin (n + 1),
        tupleDoublePrism F (x ∘ k.succ.succAbove) (y ∘ k.succ.succAbove)
            (z ∘ k.succ.succAbove) =
          tuplePrism (fun v => F (Fin.cons (x 0) v)) (y ∘ k.succ.succAbove)
              (z ∘ k.succ.succAbove) +
            tupleDoublePrism (fun v => F (Fin.cons (x 0) v)) (Fin.tail x ∘ k.succAbove)
              (Fin.tail y ∘ k.succAbove) (Fin.tail z ∘ k.succAbove) := by
      intro k
      have hx0 : (x ∘ k.succ.succAbove) 0 = x 0 := by
        simp
      have ht : ∀ u : Fin (n + 2) → α,
          Fin.tail (u ∘ k.succ.succAbove) = Fin.tail u ∘ k.succAbove := fun u => by
        funext i
        simp [Fin.tail, Fin.succ_succAbove_succ]
      rw [tupleDoublePrism_succ, hx0, ht, ht, ht]
    have e3 : ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) •
          tupleDoublePrism F (x ∘ k.succAbove) (y ∘ k.succAbove) (z ∘ k.succAbove) =
        tupleDoublePrism F (Fin.tail x) (Fin.tail y) (Fin.tail z) -
          (∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) •
              tuplePrism (fun v => F (Fin.cons (x 0) v)) (y ∘ k.succ.succAbove)
                (z ∘ k.succ.succAbove) +
            ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) •
              tupleDoublePrism (fun v => F (Fin.cons (x 0) v)) (Fin.tail x ∘ k.succAbove)
                (Fin.tail y ∘ k.succAbove) (Fin.tail z ∘ k.succAbove)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.val_succ, pow_succ,
        mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, e2, smul_add,
        Finset.sum_add_distrib]
      have hx' : x ∘ Fin.succ = Fin.tail x := rfl
      have hy' : y ∘ Fin.succ = Fin.tail y := rfl
      have hz' : z ∘ Fin.succ = Fin.tail z := rfl
      rw [hx', hy', hz']
      abel
    have e4 : ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) •
          tuplePrism (fun v => F (Fin.cons (x 0) v)) (y ∘ k.succAbove) (z ∘ k.succAbove) =
        tuplePrism (fun v => F (Fin.cons (x 0) v)) (Fin.tail y) (Fin.tail z) -
          ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) •
            tuplePrism (fun v => F (Fin.cons (x 0) v)) (y ∘ k.succ.succAbove)
              (z ∘ k.succ.succAbove) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.val_succ, pow_succ,
        mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
      have hy' : y ∘ Fin.succ = Fin.tail y := rfl
      have hz' : z ∘ Fin.succ = Fin.tail z := rfl
      rw [hy', hz', sub_eq_add_neg]
    rw [e4] at hp
    rw [e1, e3, tuplePrism_succ F x y, tuplePrism_succ F x z]
    linear_combination (norm := abel) -hp - ih

/-- For a function `F` on `(n + 2)`-tuples with vanishing coboundary, the prisms of `F` from
`x` to `y` and from `y` to `z` add up to the prism from `x` to `z`, up to the alternating sum of
the double prisms of `F` between the three tuples with one entry left out. -/
theorem tuplePrism_add_sub_eq_neg_sum {n : ℕ} {F : (Fin (n + 2) → α) → A}
    (hF : ∀ w, tupleCoboundary F w = 0) (x y z : Fin (n + 1) → α) :
    tuplePrism F x y + tuplePrism F y z - tuplePrism F x z =
      -∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) •
        tupleDoublePrism F (x ∘ k.succAbove) (y ∘ k.succAbove) (z ∘ k.succAbove) := by
  rw [← tupleDoublePrism_tupleCoboundary_sub_sum n F x y z, funext hF, tupleDoublePrism_zero_fun,
    zero_sub]

end groupCohomology
