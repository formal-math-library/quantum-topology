/-
Laurent polynomials that are sums of boundedly many signed monomials of bounded exponent.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Sums of signed monomials

A Laurent polynomial with integer coefficients is a monomial sum of exponent bound `D` and length
bound `L` when it is a sum of at most `L` terms `± T ^ j` with `|j| ≤ D`.  Equivalently, its
exponents are at most `D` in absolute value and the sum of the absolute values of its
coefficients is at most `L`.  Such bounds add under sums and multiply under products, which makes
them the tool for bounding degrees and coefficients of state sums.

Lemma-level file: no notion of the library is defined here.
-/

namespace LaurentPolynomial

/-- `IsMonomialSum D L P`: the Laurent polynomial `P` is a sum of at most `L` signed monomials
whose exponents are at most `D` in absolute value. -/
def IsMonomialSum (D L : ℕ) (P : ℤ[T;T⁻¹]) : Prop :=
  ∃ l : List (ℤˣ × ℤ), l.length ≤ L ∧ (∀ x ∈ l, x.2.natAbs ≤ D) ∧
    (l.map fun x => C (x.1 : ℤ) * T x.2).sum = P

namespace IsMonomialSum

variable {D D' L L' : ℕ} {P Q : ℤ[T;T⁻¹]}

/-- The bounds may be enlarged. -/
theorem mono (h : IsMonomialSum D L P) (hD : D ≤ D') (hL : L ≤ L') : IsMonomialSum D' L' P := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1.trans hL, fun x hx => (h2 x hx).trans hD, h3⟩

/-- The zero polynomial is an empty sum of monomials. -/
theorem zero (D L : ℕ) : IsMonomialSum D L 0 :=
  ⟨[], Nat.zero_le L, by simp, by simp⟩

/-- A monomial is a sum of one monomial. -/
theorem monomial {j : ℤ} (h : j.natAbs ≤ D) (hL : 1 ≤ L) : IsMonomialSum D L (T j) :=
  ⟨[(1, j)], by simpa using hL, by simpa using h, by simp⟩

/-- The constant `1` is a sum of one monomial. -/
theorem one (hL : 1 ≤ L) : IsMonomialSum D L 1 := by
  simpa using monomial (j := 0) (D := D) (by simp) hL

/-- The length bounds add under sums. -/
theorem add (hP : IsMonomialSum D L P) (hQ : IsMonomialSum D L' Q) :
    IsMonomialSum D (L + L') (P + Q) := by
  obtain ⟨l, h1, h2, h3⟩ := hP
  obtain ⟨l', h1', h2', h3'⟩ := hQ
  refine ⟨l ++ l', by simp only [List.length_append]; omega, fun x hx => ?_,
    by rw [List.map_append, List.sum_append, h3, h3']⟩
  rcases List.mem_append.mp hx with hx | hx
  exacts [h2 x hx, h2' x hx]

/-- The bounds do not change under negation. -/
theorem neg (hP : IsMonomialSum D L P) : IsMonomialSum D L (-P) := by
  obtain ⟨l, h1, h2, rfl⟩ := hP
  refine ⟨l.map fun x => (-x.1, x.2), by simpa using h1, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h2 y hy
  · induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, List.forall_mem_cons] at h1 h2
      simp only [List.map_cons, List.sum_cons, neg_add, ih (by omega) h2.2, Units.val_neg,
        map_neg, neg_mul]

/-- The exponent bounds add and the length bounds multiply under products. -/
theorem mul (hP : IsMonomialSum D L P) (hQ : IsMonomialSum D' L' Q) :
    IsMonomialSum (D + D') (L * L') (P * Q) := by
  obtain ⟨l, h1, h2, rfl⟩ := hP
  obtain ⟨l', h1', h2', rfl⟩ := hQ
  induction l generalizing L with
  | nil => simpa using zero (D + D') (L * L')
  | cons a l ih =>
    simp only [List.length_cons, List.forall_mem_cons] at h1 h2
    have key : IsMonomialSum (D + D') L'
        (C (a.1 : ℤ) * T a.2 * (l'.map fun x => C (x.1 : ℤ) * T x.2).sum) := by
      refine ⟨l'.map fun x => (a.1 * x.1, a.2 + x.2), by simpa using h1', fun x hx => ?_, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (Int.natAbs_add_le _ _).trans (add_le_add h2.1 (h2' y hy))
      · rw [← List.sum_map_mul_left, List.map_map]
        congr 1
        refine List.map_congr_left fun x _ => ?_
        simp only [Function.comp_apply, Units.val_mul, map_mul, T_add]
        ring
    have h := key.add (ih (L := l.length) le_rfl h2.2)
    rw [List.map_cons, List.sum_cons, add_mul]
    refine h.mono le_rfl ?_
    calc L' + l.length * L' = (l.length + 1) * L' := by ring
      _ ≤ L * L' := Nat.mul_le_mul_right _ h1

/-- The length bound of a finite sum is multiplied by the number of its terms. -/
theorem sum {α : Type*} (s : Finset α) (f : α → ℤ[T;T⁻¹])
    (h : ∀ a ∈ s, IsMonomialSum D L (f a)) : IsMonomialSum D (s.card * L) (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    exact ((h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))).mono le_rfl (by rw [add_mul]; omega)

/-- The bounds of a product of equally bounded factors. -/
theorem prod {α : Type*} (s : Finset α) (f : α → ℤ[T;T⁻¹])
    (h : ∀ a ∈ s, IsMonomialSum D L (f a)) :
    IsMonomialSum (s.card * D) (L ^ s.card) (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one (D := 0) (L := 1) le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    exact ((h a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))).mono
        (by rw [add_mul]; omega) (by rw [pow_succ'])

/-- The coefficients of a monomial sum are at most its length, and those outside the exponent
bound vanish. -/
theorem natAbs_coeff_le (h : IsMonomialSum D L P) (j : ℤ) :
    (P.coeff j).natAbs ≤ L ∧ (P.coeff j ≠ 0 → j.natAbs ≤ D) := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  induction l generalizing L with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.forall_mem_cons] at h1 h2
    obtain ⟨i1, i2⟩ := ih (L := l.length) le_rfl h2.2
    have ha : (C (a.1 : ℤ) * T a.2 : ℤ[T;T⁻¹]).coeff j = if a.2 = j then (a.1 : ℤ) else 0 := by
      rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha]
    split_ifs with hj
    · refine ⟨(Int.natAbs_add_le _ _).trans ?_, fun _ => hj ▸ h2.1⟩
      rw [Int.units_natAbs]
      omega
    · rw [zero_add]
      exact ⟨by omega, i2⟩

end IsMonomialSum

end LaurentPolynomial
