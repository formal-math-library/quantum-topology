/-
Laurent polynomials in two variables given by lists of monomials.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Lists of monomials for Laurent polynomials in two variables

Elements of `ℤ[a, a⁻¹][z, z⁻¹]`, the Laurent polynomials in `z` over the Laurent polynomials in `a`
over `ℤ`, are written as lists of triples `(i, j, c)`, each standing for the monomial
`c * a ^ i * z ^ j`.  Sums, products and powers are computed on lists, and two lists are compared
through a normal form (sorted by exponents, like terms collected, zero terms removed), so that
identities between explicit Laurent polynomials are settled by evaluation.

## Main statements

* `LaurentList.interp_mulL`, `LaurentList.interp_powL`: products and powers of lists.
* `LaurentList.interp_eq_of_normL_eq`: lists with the same normal form give the same polynomial.
* `LaurentList.interp_ne_of_coeffL_ne`: lists with different coefficients at some pair of
  exponents give different polynomials.
-/

namespace LaurentList

open LaurentPolynomial

/-- The monomial `c * a ^ i * z ^ j` for the triple `(i, j, c)`. -/
noncomputable def mono (m : ℤ × ℤ × ℤ) : LaurentPolynomial (LaurentPolynomial ℤ) :=
  C (C m.2.2 * T m.1) * T m.2.1

/-- The Laurent polynomial given by a list of monomials: their sum. -/
noncomputable def interp (p : List (ℤ × ℤ × ℤ)) : LaurentPolynomial (LaurentPolynomial ℤ) :=
  (p.map mono).sum

/-- The product of two lists of monomials: all products of a monomial of the first with a monomial
of the second. -/
def mulL (p q : List (ℤ × ℤ × ℤ)) : List (ℤ × ℤ × ℤ) :=
  p.flatMap fun m => q.map fun m' => (m.1 + m'.1, m.2.1 + m'.2.1, m.2.2 * m'.2.2)

/-- The `k`-th power of a list of monomials. -/
def powL (p : List (ℤ × ℤ × ℤ)) : ℕ → List (ℤ × ℤ × ℤ)
  | 0 => [(0, 0, 1)]
  | k + 1 => mulL p (powL p k)

/-- The coefficient of `a ^ i * z ^ j` in a list of monomials. -/
def coeffL (p : List (ℤ × ℤ × ℤ)) (i j : ℤ) : ℤ :=
  (p.map fun m => if m.1 = i ∧ m.2.1 = j then m.2.2 else 0).sum

/-- Insert a monomial into a list sorted by exponents, adding it to the term with the same
exponents if there is one, and leaving out a zero term. -/
def insertL (m : ℤ × ℤ × ℤ) : List (ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ)
  | [] => if m.2.2 = 0 then [] else [m]
  | m' :: p =>
    if m.1 = m'.1 ∧ m.2.1 = m'.2.1 then
      (if m.2.2 + m'.2.2 = 0 then p else (m.1, m.2.1, m.2.2 + m'.2.2) :: p)
    else if m.1 < m'.1 ∨ (m.1 = m'.1 ∧ m.2.1 < m'.2.1) then
      (if m.2.2 = 0 then m' :: p else m :: m' :: p)
    else m' :: insertL m p

/-- The normal form of a list of monomials: sorted by exponents, with like terms collected and
zero terms removed. -/
def normL (p : List (ℤ × ℤ × ℤ)) : List (ℤ × ℤ × ℤ) := p.foldr insertL []

@[simp] theorem interp_nil : interp [] = 0 := rfl

@[simp] theorem interp_cons (m : ℤ × ℤ × ℤ) (p : List (ℤ × ℤ × ℤ)) :
    interp (m :: p) = mono m + interp p := by
  simp [interp]

theorem interp_append (p q : List (ℤ × ℤ × ℤ)) : interp (p ++ q) = interp p + interp q := by
  simp [interp]

/-- The polynomial of a list obtained by concatenating lists is the sum of their polynomials. -/
theorem interp_flatMap {α : Type*} (l : List α) (f : α → List (ℤ × ℤ × ℤ)) :
    interp (l.flatMap f) = (l.map fun x => interp (f x)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [interp_append, ih]

/-- A monomial as a product: coefficient, power of `a`, power of `z`. -/
theorem mono_eq (i j c : ℤ) :
    mono (i, j, c) = (c : LaurentPolynomial (LaurentPolynomial ℤ)) * C (T i) * T j := by
  simp [mono]

/-- The product of two monomials. -/
theorem mono_mul (m m' : ℤ × ℤ × ℤ) :
    mono m * mono m' = mono (m.1 + m'.1, m.2.1 + m'.2.1, m.2.2 * m'.2.2) := by
  simp only [mono, T_add, map_mul]
  ring

/-- A monomial with coefficient zero is zero. -/
theorem mono_zero (i j : ℤ) : mono (i, j, 0) = 0 := by simp [mono]

/-- Monomials with the same exponents add by adding their coefficients. -/
theorem mono_add (i j c c' : ℤ) : mono (i, j, c) + mono (i, j, c') = mono (i, j, c + c') := by
  simp only [mono]
  rw [← add_mul, ← map_add, ← add_mul, ← map_add]

theorem interp_mulL (p q : List (ℤ × ℤ × ℤ)) : interp (mulL p q) = interp p * interp q := by
  induction p with
  | nil => simp [mulL]
  | cons m p ih =>
    have h : ∀ q : List (ℤ × ℤ × ℤ),
        interp (q.map fun m' => (m.1 + m'.1, m.2.1 + m'.2.1, m.2.2 * m'.2.2)) =
          mono m * interp q := by
      intro q
      induction q with
      | nil => simp
      | cons m' q ihq => simp [ihq, mono_mul, mul_add]
    have e : mulL (m :: p) q =
        (q.map fun m' => (m.1 + m'.1, m.2.1 + m'.2.1, m.2.2 * m'.2.2)) ++ mulL p q := by
      simp [mulL]
    rw [e, interp_append, h, ih, interp_cons, add_mul]

theorem interp_powL (p : List (ℤ × ℤ × ℤ)) (k : ℕ) : interp (powL p k) = interp p ^ k := by
  induction k with
  | zero => simp [powL, mono]
  | succ k ih => rw [powL, interp_mulL, ih, pow_succ, mul_comm]

theorem interp_insertL (m : ℤ × ℤ × ℤ) (p : List (ℤ × ℤ × ℤ)) :
    interp (insertL m p) = mono m + interp p := by
  obtain ⟨i, j, c⟩ := m
  induction p with
  | nil =>
    by_cases h : c = 0
    · simp [insertL, h, mono_zero]
    · simp [insertL, h]
  | cons m' p ih =>
    obtain ⟨i', j', c'⟩ := m'
    simp only [insertL]
    split_ifs with h1 h2 h3 h4
    · obtain ⟨rfl, rfl⟩ := h1
      rw [interp_cons, ← add_assoc, mono_add, h2, mono_zero, zero_add]
    · obtain ⟨rfl, rfl⟩ := h1
      rw [interp_cons, interp_cons, ← add_assoc, mono_add]
    · rw [h4, mono_zero, zero_add]
    · rw [interp_cons]
    · rw [interp_cons, ih, interp_cons]
      ring

theorem interp_normL (p : List (ℤ × ℤ × ℤ)) : interp (normL p) = interp p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    have e : normL (m :: p) = insertL m (normL p) := rfl
    rw [e, interp_insertL, ih, interp_cons]

/-- Two lists of monomials with the same normal form give the same Laurent polynomial. -/
theorem interp_eq_of_normL_eq {p q : List (ℤ × ℤ × ℤ)} (h : normL p = normL q) :
    interp p = interp q := by
  rw [← interp_normL p, h, interp_normL]

/-- The coefficients of a monomial. -/
theorem coeff_mono (m : ℤ × ℤ × ℤ) (i j : ℤ) :
    ((mono m).coeff j).coeff i = if m.1 = i ∧ m.2.1 = j then m.2.2 else 0 := by
  rw [mono, ← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases hj : m.2.1 = j
  · rw [if_pos hj, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [hj]
  · rw [if_neg hj]
    simp [hj]

/-- The coefficients of the Laurent polynomial of a list of monomials. -/
theorem coeff_interp (p : List (ℤ × ℤ × ℤ)) (i j : ℤ) :
    ((interp p).coeff j).coeff i = coeffL p i j := by
  induction p with
  | nil => simp [coeffL]
  | cons m p ih =>
    rw [interp_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih, coeff_mono]
    simp [coeffL]

/-- Two lists of monomials whose coefficients differ at some pair of exponents give different
Laurent polynomials. -/
theorem interp_ne_of_coeffL_ne {p q : List (ℤ × ℤ × ℤ)} (i j : ℤ)
    (h : coeffL p i j ≠ coeffL q i j) : interp p ≠ interp q := by
  intro e
  apply h
  rw [← coeff_interp, ← coeff_interp, e]

/-- A sum of polynomials, each given by a list of monomials, is given by the concatenation of the
lists. -/
theorem sum_map_eq_interp {α : Type*} (l : List α)
    (f : α → LaurentPolynomial (LaurentPolynomial ℤ)) (g : α → List (ℤ × ℤ × ℤ))
    (h : ∀ x, f x = interp (g x)) : (l.map f).sum = interp (l.flatMap g) := by
  rw [interp_flatMap]
  congr 1
  exact List.map_congr_left fun x _ => h x

/-- The product `s * z ^ t * a ^ w * ((a ^ p - a ^ q) * z ^ r) ^ k` as a list of monomials. -/
theorem term_eq_interp (s t w p q r : ℤ) (k : ℕ) :
    (s : LaurentPolynomial (LaurentPolynomial ℤ)) * T t * C (T w) * (C (T p - T q) * T r) ^ k =
      interp (mulL [(w, t, s)] (powL [(p, r, 1), (q, r, -1)] k)) := by
  have h1 : interp [(w, t, s)] = (s : LaurentPolynomial (LaurentPolynomial ℤ)) * T t * C (T w) := by
    simp only [interp_cons, interp_nil, mono, add_zero, map_mul]
    have : (C (C s : LaurentPolynomial ℤ) : LaurentPolynomial (LaurentPolynomial ℤ)) = (s : LaurentPolynomial (LaurentPolynomial ℤ)) := by
      simp
    rw [this]
    ring
  have h2 : interp [(p, r, 1), (q, r, -1)] = C (T p - T q) * T r := by
    simp only [interp_cons, interp_nil, mono, add_zero, map_sub]
    simp
    ring
  rw [interp_mulL, interp_powL, h1, h2]

/-- A sum of terms `σ ^ m * z ^ t * a ^ w * ((a ^ p - a ^ q) * z ^ r) ^ e c` over a list of
quadruples `(t, m, w, c)`, with `σ` an integer, is the polynomial `P` as soon as a list of monomials
for `P` has the same normal form as the list of monomials of the sum. -/
theorem sum_terms_eq {ls : List (ℕ × ℕ × ℤ × ℕ)} {m : List (ℤ × ℤ × ℤ)}
    {P σ : LaurentPolynomial (LaurentPolynomial ℤ)} (s p q r : ℤ) (e : ℕ → ℕ)
    (hσ : σ = (s : LaurentPolynomial (LaurentPolynomial ℤ)))
    (h : normL (ls.flatMap fun l =>
      mulL [(l.2.2.1, (l.1 : ℤ), s ^ l.2.1)] (powL [(p, r, 1), (q, r, -1)] (e l.2.2.2))) = normL m)
    (hP : interp m = P) :
    (ls.map fun l => σ ^ l.2.1 * T (l.1 : ℤ) * C (T l.2.2.1 : LaurentPolynomial ℤ) *
      (C (T p - T q : LaurentPolynomial ℤ) * T r) ^ e l.2.2.2).sum = P := by
  rw [← hP, ← interp_eq_of_normL_eq h]
  apply sum_map_eq_interp
  intro l
  rw [← term_eq_interp, hσ]
  push_cast
  rfl

/-- A sum of terms as in `sum_terms_eq` differs from the polynomial `P` as soon as the coefficients
at some pair of exponents differ. -/
theorem sum_terms_ne {ls : List (ℕ × ℕ × ℤ × ℕ)} {m : List (ℤ × ℤ × ℤ)}
    {P σ : LaurentPolynomial (LaurentPolynomial ℤ)} (s p q r : ℤ) (e : ℕ → ℕ) (i j : ℤ)
    (hσ : σ = (s : LaurentPolynomial (LaurentPolynomial ℤ)))
    (h : coeffL (ls.flatMap fun l =>
      mulL [(l.2.2.1, (l.1 : ℤ), s ^ l.2.1)] (powL [(p, r, 1), (q, r, -1)] (e l.2.2.2))) i j ≠
        coeffL m i j)
    (hP : interp m = P) :
    (ls.map fun l => σ ^ l.2.1 * T (l.1 : ℤ) * C (T l.2.2.1 : LaurentPolynomial ℤ) *
      (C (T p - T q : LaurentPolynomial ℤ) * T r) ^ e l.2.2.2).sum ≠ P := by
  rw [← hP]
  have e1 : (ls.map fun l => σ ^ l.2.1 * T (l.1 : ℤ) * C (T l.2.2.1 : LaurentPolynomial ℤ) *
      (C (T p - T q : LaurentPolynomial ℤ) * T r) ^ e l.2.2.2).sum =
      interp (ls.flatMap fun l =>
        mulL [(l.2.2.1, (l.1 : ℤ), s ^ l.2.1)] (powL [(p, r, 1), (q, r, -1)] (e l.2.2.2))) := by
    apply sum_map_eq_interp
    intro l
    rw [← term_eq_interp, hσ]
    push_cast
    rfl
  rw [e1]
  exact interp_ne_of_coeffL_ne i j h

/-- Two polynomials given by lists of monomials whose coefficients differ at some pair of exponents
are different. -/
theorem ne_of_coeffL_ne {P Q : LaurentPolynomial (LaurentPolynomial ℤ)} {m m' : List (ℤ × ℤ × ℤ)}
    (i j : ℤ) (hP : interp m = P) (hQ : interp m' = Q) (h : coeffL m i j ≠ coeffL m' i j) :
    P ≠ Q := by
  rw [← hP, ← hQ]
  exact interp_ne_of_coeffL_ne i j h

/-- The skein relation `a * P - a⁻¹ * Q = z * R` between three polynomials given by lists of
monomials, checked on normal forms. -/
theorem skein_of_interp {P Q R : LaurentPolynomial (LaurentPolynomial ℤ)}
    {m m' m'' : List (ℤ × ℤ × ℤ)} (hP : interp m = P) (hQ : interp m' = Q)
    (hR : interp m'' = R)
    (h : normL (mulL [(1, 0, 1)] m ++ mulL [(-1, 0, -1)] m') = normL (mulL [(0, 1, 1)] m'')) :
    C (T 1) * P - C (T (-1)) * Q = T 1 * R := by
  have e := interp_eq_of_normL_eq h
  rw [interp_append, interp_mulL, interp_mulL, interp_mulL, hP, hQ, hR] at e
  simp only [interp_cons, interp_nil, mono_eq, add_zero] at e
  simp only [Int.cast_one, Int.cast_neg, T_zero, mul_one, one_mul, map_one] at e
  rw [← e]
  ring

end LaurentList
