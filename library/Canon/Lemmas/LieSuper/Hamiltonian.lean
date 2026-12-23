import Canon.Lemmas.LieSuper.Kac.EvenPart
import Canon.Lemmas.LieSuper.StructureConstants
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# The Hamiltonian Lie superalgebras

Let `ξ_1, …, ξ_n` be odd variables over a field `F`.  Their monomials `ξ^a` are indexed by the
exponents `a : Fin n → ZMod 2`.  The Poisson bracket of two monomials with exactly one common
variable is `± ξ^(a + b)`, and the bracket of two other monomials is zero.  The **Hamiltonian Lie
superalgebra** `H(n)` is spanned by the monomials other than `1` and the product of all the
variables, with the Poisson bracket read modulo constants.

For `n = 6` it shows that the three conditions of Kac on a basic classical Lie superalgebra are
independent in one respect: `H(6)` is simple and carries a non-degenerate even supersymmetric
invariant form, the coefficient of `ξ_1 ⋯ ξ_6` in the product of two functions, but its even part
is not reductive.

## Main definitions

* `ComparisonTheorems.BasicClassical.Hamiltonian.constants F n`: the structure constants of `H(n)`.
* `ComparisonTheorems.BasicClassical.Hamiltonian.algebra F n`: the Lie superalgebra `H(n)`.

## Main statements

* `ComparisonTheorems.BasicClassical.Hamiltonian.isSimple`: `H(n)` is simple for `n ≥ 4`.
* `ComparisonTheorems.BasicClassical.Hamiltonian.isMetrized`: `H(n)` carries an invariant form for even
  `n`.
* `ComparisonTheorems.BasicClassical.Hamiltonian.not_hasCentralRadical`: the even part of `H(n)` is not
  reductive for even `n ≥ 6`.
-/

namespace ComparisonTheorems.BasicClassical

namespace Hamiltonian

open Finset

/-! ### Exponents of monomials in odd variables -/

section Exponents

variable {n : ℕ}

/-- The number of variables that occur in both monomials `ξ^a` and `ξ^b`. -/
def meet (a b : Fin n → ZMod 2) : ℕ :=
  ∑ i, (a i * b i).val

/-- The number of variables that occur in all three monomials `ξ^a`, `ξ^b` and `ξ^c`. -/
def meet₃ (a b c : Fin n → ZMod 2) : ℕ :=
  ∑ i, (a i * b i * c i).val

/-- The parity of the monomial `ξ^a`, the number of its variables modulo two. -/
def parity (a : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i, a i

/-- The number of pairs of a variable of `ξ^a` and an earlier variable of `ξ^b`, modulo two. -/
def inversions (a b : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i, ∑ j, if j < i then a i * b j else 0

/-- Exponents are added modulo two. -/
theorem add_self (a : Fin n → ZMod 2) : a + a = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (a i)

/-- Two exponents with sum zero are equal. -/
theorem eq_of_add_eq_zero {a b : Fin n → ZMod 2} (h : a + b = 0) : a = b := by
  rw [eq_neg_of_add_eq_zero_left h]
  exact neg_eq_of_add_eq_zero_left (add_self b)

/-- An exponent can be moved to the other side of an equation. -/
theorem eq_add_of_add_eq {a b c : Fin n → ZMod 2} (h : a + b = c) : b = c + a := by
  rw [← h, add_right_comm, add_self, zero_add]

/-- The number of common variables does not depend on the order. -/
theorem meet_comm (a b : Fin n → ZMod 2) : meet a b = meet b a :=
  sum_congr rfl fun i _ => by rw [mul_comm]

/-- The number of variables that `ξ^a` has in common with `ξ^(b + c)`. -/
theorem meet_add (a b c : Fin n → ZMod 2) :
    meet a (b + c) + 2 * meet₃ a b c = meet a b + meet a c := by
  have key : ∀ x y z : ZMod 2, (x * (y + z)).val + 2 * (x * y * z).val =
      (x * y).val + (x * z).val := by decide
  rw [meet, meet₃, meet, meet, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => key _ _ _

/-- The variables common to three monomials are common to the first two. -/
theorem meet₃_le (a b c : Fin n → ZMod 2) : meet₃ a b c ≤ meet a b := by
  have key : ∀ x y z : ZMod 2, (x * y * z).val ≤ (x * y).val := by decide
  exact sum_le_sum fun i _ => key _ _ _

/-- The number of variables common to three monomials does not change when they are rotated. -/
theorem meet₃_rotate (a b c : Fin n → ZMod 2) : meet₃ a b c = meet₃ b c a :=
  sum_congr rfl fun i _ => by ring_nf

/-- The number of common variables modulo two. -/
theorem cast_meet (a b : Fin n → ZMod 2) : (meet a b : ZMod 2) = ∑ i, a i * b i := by
  rw [meet, Nat.cast_sum]
  exact sum_congr rfl fun i _ => ZMod.natCast_zmod_val _

/-- The parity is additive. -/
theorem parity_add (a b : Fin n → ZMod 2) : parity (a + b) = parity a + parity b :=
  sum_add_distrib

/-- The number of inversions is additive in the second monomial. -/
theorem inversions_add_right (a b c : Fin n → ZMod 2) :
    inversions a (b + c) = inversions a b + inversions a c := by
  rw [inversions, inversions, inversions, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Pi.add_apply, mul_add]
  · rw [add_zero]

/-- The number of inversions is additive in the first monomial. -/
theorem inversions_add_left (a b c : Fin n → ZMod 2) :
    inversions (a + b) c = inversions a c + inversions b c := by
  rw [inversions, inversions, inversions, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Pi.add_apply, add_mul]
  · rw [add_zero]

/-- The number of inversions of two monomials in the other order. -/
theorem inversions_comm (a b : Fin n → ZMod 2) :
    inversions b a = inversions a b + parity a * parity b + meet a b := by
  have h1 : parity a * parity b = inversions a b + inversions b a + meet a b := by
    have h2 : inversions b a = ∑ i, ∑ j, if i < j then a i * b j else 0 := by
      rw [inversions, sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    have h3 : (meet a b : ZMod 2) = ∑ i, ∑ j, if i = j then a i * b j else 0 := by
      rw [cast_meet]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_ite_eq univ i (fun j => a i * b j), if_pos (mem_univ i)]
    rw [h2, h3, inversions, parity, parity, sum_mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have h2 : ∀ x y z : ZMod 2, y = x + (x + y + z) + z := by decide
  rw [h1]
  exact h2 _ _ _

end Exponents

/-! ### Signs -/

section Signs

variable {F : Type*} [Field F]

/-- The sign `(-1)^u` of a number modulo two. -/
def sgn (F : Type*) [Field F] (u : ZMod 2) : F :=
  (-1) ^ u.val

/-- The sign of an even number is `1`. -/
theorem sgn_zero : sgn F 0 = 1 := by
  simp [sgn]

/-- The sign of an odd number is `-1`. -/
theorem sgn_one : sgn F 1 = -1 := by
  simp [sgn, ZMod.val_one]

/-- The sign of a sum is the product of the signs. -/
theorem sgn_add (u v : ZMod 2) : sgn F (u + v) = sgn F u * sgn F v := by
  rcases ZMod.two_eq_zero_or_one u with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one v with rfl | rfl
  · simp [sgn_zero]
  · simp [sgn_zero]
  · simp [sgn_zero]
  · rw [show (1 : ZMod 2) + 1 = 0 from rfl, sgn_zero, sgn_one]
    ring

/-- The square of a sign is `1`. -/
theorem sgn_mul_self (u : ZMod 2) : sgn F u * sgn F u = 1 := by
  rw [← sgn_add, CharTwo.add_self_eq_zero, sgn_zero]

/-- A sign is not zero. -/
theorem sgn_ne_zero (u : ZMod 2) : sgn F u ≠ 0 := fun h => by
  have h1 := sgn_mul_self (F := F) u
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-- The sign `(-1)^(u v)` of the graded laws. -/
theorem neg_one_pow_val_mul (u v : ZMod 2) : (-1 : F) ^ (u.val * v.val) = sgn F (u * v) := by
  rcases ZMod.two_eq_zero_or_one u with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one v with rfl | rfl <;> simp [sgn, ZMod.val_one]

end Signs

/-- The exponents of the monomials in `n` odd variables other than `1` and the product of all the
variables. -/
abbrev Index (n : ℕ) : Type :=
  {a : Fin n → ZMod 2 // a ≠ 0 ∧ a ≠ 1}

/-- The coefficient of `ξ^(a + b)` in the Poisson bracket of `ξ^a` and `ξ^b`. -/
def coeff (F : Type*) [Field F] {n : ℕ} (a b : Fin n → ZMod 2) : F :=
  if meet a b = 1 then sgn F (inversions a b) else 0

section Laws

variable {F : Type*} [Field F] {n : ℕ}

/-- The monomial `1` has no variable. -/
theorem meet_zero_right (a : Fin n → ZMod 2) : meet a 0 = 0 :=
  sum_eq_zero fun i _ => by simp

/-- Two monomials with exactly one common variable do not make up all the variables. -/
theorem add_ne_one {a b : Fin n → ZMod 2} (h : meet a b = 1) : a + b ≠ 1 := by
  intro h1
  have h2 : meet a b = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have h3 : a i + b i = 1 := congrFun h1 i
    have key : ∀ x y : ZMod 2, x + y = 1 → (x * y).val = 0 := by decide
    exact key _ _ h3
  omega

/-- The coefficients of an iterated bracket of monomials. -/
theorem sum_coeff_mul_coeff (a b c d : Index n) :
    ∑ m : Index n, (if b.1 + c.1 = m.1 then coeff F b.1 c.1 else 0) *
      (if a.1 + m.1 = d.1 then coeff F a.1 m.1 else 0) =
      if a.1 + b.1 + c.1 = d.1 then coeff F b.1 c.1 * coeff F a.1 (b.1 + c.1) else 0 := by
  by_cases h : b.1 + c.1 ≠ 0 ∧ b.1 + c.1 ≠ 1
  · rw [sum_eq_single ⟨b.1 + c.1, h⟩]
    · rw [if_pos rfl, ← add_assoc]
      split_ifs <;> simp
    · intro m _ hm
      rw [if_neg (fun h1 => hm (Subtype.ext h1.symm)), zero_mul]
    · intro h1
      exact absurd (mem_univ _) h1
  · have h1 : coeff F b.1 c.1 * coeff F a.1 (b.1 + c.1) = 0 := by
      by_cases h0 : b.1 + c.1 = 0
      · rw [h0, coeff, coeff, meet_zero_right, if_neg (by norm_num : ¬(0 = 1)), mul_zero]
      · have h2 : b.1 + c.1 = 1 := by
          by_contra h2
          exact h ⟨h0, h2⟩
        rw [coeff, if_neg (fun h3 => add_ne_one h3 h2), zero_mul]
    rw [h1, ite_self]
    refine sum_eq_zero fun m _ => ?_
    rw [if_neg (fun h2 => h (by rw [h2]; exact m.2)), zero_mul]

/-- The sign of a natural number that is odd. -/
theorem sgn_natCast_of_odd {k : ℕ} (hk : k % 2 = 1) : sgn F (k : ZMod 2) = -1 := by
  rw [show (k : ZMod 2) = 1 by rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hk, sgn_one]

/-- The graded Jacobi identity for the coefficients of the Poisson bracket. -/
theorem jacobi_coeff (a b c : Fin n → ZMod 2) :
    sgn F (parity c * parity a) * (coeff F b c * coeff F a (b + c)) +
      sgn F (parity b * parity c) * (coeff F a b * coeff F c (a + b)) +
      sgn F (parity a * parity b) * (coeff F c a * coeff F b (c + a)) = 0 := by
  have h1 := meet_add a b c
  have h2 := meet_add c a b
  have h3 := meet_add b c a
  have t1 := meet₃_le a b c
  have t2 := meet₃_le b c a
  have t3 := meet₃_le c a b
  rw [← meet₃_rotate a b c] at h3 t2
  rw [meet₃_rotate c a b] at h2 t3
  rw [meet_comm a c] at h1
  rw [meet_comm c b] at h2
  rw [meet_comm b a] at h3
  -- the signs of the second and the third term against the first
  have s2 : sgn F (parity b * parity c) * (sgn F (inversions a b) * sgn F (inversions c (a + b))) =
      sgn F (parity c * parity a) * (sgn F (inversions b c) * sgn F (inversions a (b + c))) *
        sgn F ((meet c a + meet b c : ℕ) : ZMod 2) := by
    rw [inversions_add_right, inversions_add_right, inversions_comm a c, inversions_comm b c,
      Nat.cast_add, meet_comm a c]
    simp only [sgn_add, mul_comm (parity a) (parity c)]
    linear_combination (sgn F (inversions a b) * sgn F (inversions a c) *
      sgn F (parity c * parity a) * sgn F (meet c a : ZMod 2) * sgn F (inversions b c) *
      sgn F (meet b c : ZMod 2)) * sgn_mul_self (F := F) (parity b * parity c)
  have s3 : sgn F (parity a * parity b) * (sgn F (inversions c a) * sgn F (inversions b (c + a))) =
      sgn F (parity c * parity a) * (sgn F (inversions b c) * sgn F (inversions a (b + c))) *
        sgn F ((meet c a + meet a b : ℕ) : ZMod 2) := by
    rw [inversions_add_right, inversions_add_right, inversions_comm a c, inversions_comm a b,
      Nat.cast_add, meet_comm a c]
    simp only [sgn_add, mul_comm (parity a) (parity c)]
    linear_combination (sgn F (inversions a b) * sgn F (inversions a c) *
      sgn F (parity c * parity a) * sgn F (meet c a : ZMod 2) * sgn F (inversions b c) *
      sgn F (meet a b : ZMod 2)) * sgn_mul_self (F := F) (parity a * parity b)
  simp only [coeff]
  by_cases hP : meet b c = 1 ∧ meet a (b + c) = 1
  · rw [if_pos hP.1, if_pos hP.2]
    by_cases hx : meet a b = 1
    · rw [if_pos hx, if_pos (by omega : meet c (a + b) = 1), if_neg (by omega : ¬meet c a = 1), s2,
        sgn_natCast_of_odd (by omega)]
      ring
    · rw [if_neg hx, if_pos (by omega : meet c a = 1), if_pos (by omega : meet b (c + a) = 1), s3,
        sgn_natCast_of_odd (by omega)]
      ring
  · have hP' : (if meet b c = 1 then sgn F (inversions b c) else 0) *
        (if meet a (b + c) = 1 then sgn F (inversions a (b + c)) else 0) = 0 := by
      by_cases hy : meet b c = 1
      · rw [if_neg (fun h => hP ⟨hy, h⟩), mul_zero]
      · rw [if_neg hy, zero_mul]
    rw [hP']
    by_cases hQ : meet a b = 1 ∧ meet c (a + b) = 1
    · rw [if_pos hQ.1, if_pos hQ.2, if_pos (by omega : meet c a = 1),
        if_pos (by omega : meet b (c + a) = 1), s2, s3,
        sgn_natCast_of_odd (by omega),
        show sgn F ((meet c a + meet a b : ℕ) : ZMod 2) = 1 by
          have h4 : (meet c a + meet a b) = 2 := by omega
          rw [h4]
          exact sgn_zero]
      ring
    · have hQ' : (if meet a b = 1 then sgn F (inversions a b) else 0) *
          (if meet c (a + b) = 1 then sgn F (inversions c (a + b)) else 0) = 0 := by
        by_cases hx : meet a b = 1
        · rw [if_neg (fun h => hQ ⟨hx, h⟩), mul_zero]
        · rw [if_neg hx, zero_mul]
      have hR' : (if meet c a = 1 then sgn F (inversions c a) else 0) *
          (if meet b (c + a) = 1 then sgn F (inversions b (c + a)) else 0) = 0 := by
        by_cases hz : meet c a = 1
        · rw [if_neg (by omega : ¬meet b (c + a) = 1), mul_zero]
        · rw [if_neg hz, zero_mul]
      rw [hQ', hR']
      ring

end Laws

/-- The structure constants of the **Hamiltonian Lie superalgebra** `H(n)`. -/
def constants (F : Type*) [Field F] (n : ℕ) : SuperConstants F (Index n) where
  p a := parity a.1
  C a b c := if a.1 + b.1 = c.1 then coeff F a.1 b.1 else 0
  degree a b c h := if_neg fun h1 => h (by rw [← h1, parity_add])
  skew a b c := by
    rw [add_comm b.1 a.1, neg_one_pow_val_mul]
    split_ifs
    · rw [coeff, coeff, meet_comm b.1 a.1]
      split_ifs with h1
      · rw [inversions_comm a.1 b.1, h1, Nat.cast_one, sgn_add, sgn_add, sgn_one]
        linear_combination (-sgn F (inversions a.1 b.1)) *
          sgn_mul_self (F := F) (parity a.1 * parity b.1)
      · ring
    · ring
  jacobi a b c d := by
    simp only [neg_one_pow_val_mul]
    rw [sum_coeff_mul_coeff, sum_coeff_mul_coeff, sum_coeff_mul_coeff,
      show c.1 + a.1 + b.1 = a.1 + b.1 + c.1 by abel,
      show b.1 + c.1 + a.1 = a.1 + b.1 + c.1 by abel]
    split_ifs
    · exact jacobi_coeff a.1 b.1 c.1
    · ring

variable {F : Type*} [Field F] {n : ℕ}

/-- The **Hamiltonian Lie superalgebra** `H(n)`. -/
abbrev algebra (F : Type*) [Field F] (n : ℕ) : LieSuperalgebraB F (Index n → F) :=
  (constants F n).toLieSuperalgebra

/-- The monomial `ξ^a` as an element of `H(n)`. -/
def monomial (F : Type*) [Field F] (a : Index n) : Index n → F :=
  Pi.single a 1

/-- The bracket with a monomial. -/
theorem bracket_monomial_apply (a : Index n) (x : Index n → F) (c : Index n) :
    (algebra F n).bracket (monomial F a) x c =
      if h : c.1 + a.1 ≠ 0 ∧ c.1 + a.1 ≠ 1 then coeff F a.1 (c.1 + a.1) * x ⟨c.1 + a.1, h⟩
      else 0 := by
  change ∑ a' : Index n, ∑ b : Index n, (Pi.single a (1 : F) : Index n → F) a' * x b *
    (if a'.1 + b.1 = c.1 then coeff F a'.1 b.1 else 0) = _
  rw [sum_eq_single a (fun a' _ h => by simp [Pi.single_eq_of_ne h])
    (fun h => absurd (mem_univ _) h)]
  simp only [Pi.single_eq_same, one_mul]
  have key : ∀ b : Index n, a.1 + b.1 = c.1 ↔ b.1 = c.1 + a.1 := fun b => by
    constructor
    · intro h
      rw [← h, add_comm a.1, add_assoc, add_self, add_zero]
    · intro h
      rw [h, add_comm c.1, ← add_assoc, add_self, zero_add]
  split_ifs with h
  · rw [sum_eq_single ⟨c.1 + a.1, h⟩]
    · rw [if_pos ((key _).2 rfl), mul_comm]
    · intro b _ hb
      rw [if_neg (fun h1 => hb (Subtype.ext ((key b).1 h1))), mul_zero]
    · exact fun h1 => absurd (mem_univ _) h1
  · refine sum_eq_zero fun b _ => ?_
    rw [if_neg (fun h1 => h (by rw [← (key b).1 h1]; exact b.2)), mul_zero]

/-- The bracket of two monomials with one common variable. -/
theorem bracket_monomial_monomial (a b : Index n) (h : a.1 + b.1 ≠ 0 ∧ a.1 + b.1 ≠ 1)
    (hab : meet a.1 b.1 = 1) : (algebra F n).bracket (monomial F a) (monomial F b) =
      sgn F (inversions a.1 b.1) • monomial F ⟨a.1 + b.1, h⟩ := by
  rw [monomial, monomial, (constants F n).bracket_single]
  funext c
  change (if a.1 + b.1 = c.1 then coeff F a.1 b.1 else 0) = _
  rw [Pi.smul_apply, smul_eq_mul, monomial]
  by_cases hc : a.1 + b.1 = c.1
  · rw [if_pos hc, coeff, if_pos hab, show c = ⟨a.1 + b.1, h⟩ from Subtype.ext hc.symm,
      Pi.single_eq_same, mul_one]
  · rw [if_neg hc, Pi.single_eq_of_ne (fun h1 => hc (by rw [h1])), mul_zero]

/-! ### Simplicity -/

/-- The number of variables of the monomial `ξ^a`. -/
def size (a : Fin n → ZMod 2) : ℕ :=
  ∑ i, (a i).val

/-- The variable `ξ_i` has one variable in common with `ξ^a` exactly when it occurs in it. -/
theorem meet_single (a : Fin n → ZMod 2) (i : Fin n) : meet (Pi.single i 1) a = (a i).val := by
  rw [meet, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · exact fun h => absurd (mem_univ _) h

/-- The number of variables of `ξ^(a + b)`. -/
theorem size_add (a b : Fin n → ZMod 2) : size (a + b) + 2 * meet a b = size a + size b := by
  have key : ∀ x y : ZMod 2, (x + y).val + 2 * (x * y).val = x.val + y.val := by decide
  rw [size, meet, size, size, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => key _ _

/-- A variable has one variable. -/
theorem size_single (i : Fin n) : size (Pi.single i (1 : ZMod 2)) = 1 := by
  rw [size, sum_eq_single i]
  · simp [ZMod.val_one]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · exact fun h => absurd (mem_univ _) h

/-- The product of two different variables has two variables. -/
theorem size_pair {i j : Fin n} (hij : i ≠ j) :
    size (Pi.single i 1 + Pi.single j 1 : Fin n → ZMod 2) = 2 := by
  have h := size_add (Pi.single i 1 : Fin n → ZMod 2) (Pi.single j 1)
  rw [meet_single, Pi.single_eq_of_ne hij, ZMod.val_zero, size_single, size_single] at h
  omega

/-- The product of all the variables has `n` variables. -/
theorem size_one : size (1 : Fin n → ZMod 2) = n := by
  simp [size, ZMod.val_one]

/-- A monomial without variables is `1`. -/
theorem size_eq_zero {a : Fin n → ZMod 2} (h : size a = 0) : a = 0 := by
  funext i
  have h1 := (sum_eq_zero_iff.1 h) i (mem_univ i)
  exact (ZMod.val_eq_zero _).1 h1

/-- The monomial `1` has no variables. -/
theorem size_zero : size (0 : Fin n → ZMod 2) = 0 := by
  simp [size]

/-- The single variable `ξ_i`, as an exponent. -/
def var (h : 2 ≤ n) (i : Fin n) : Index n :=
  ⟨Pi.single i 1, fun h0 => by simpa using congrFun h0 i, fun h1 => by
    have h2 := congrArg size h1
    rw [size_single, size_one] at h2
    omega⟩

/-- The exponent of `ξ_i`. -/
theorem var_coe (h : 2 ≤ n) (i : Fin n) : (var h i).1 = Pi.single i 1 :=
  rfl

/-- Two different monomials are separated by the bracket with a third: it kills exactly one of
them. -/
theorem exists_separating (hn : 3 ≤ n) (b b' : Index n) (hne : b ≠ b') :
    ∃ a : Index n, (meet a.1 b.1 = 1 ∧ (b.1 + a.1 ≠ 0 ∧ b.1 + a.1 ≠ 1) ∧ meet a.1 b'.1 ≠ 1) ∨
      (meet a.1 b'.1 = 1 ∧ (b'.1 + a.1 ≠ 0 ∧ b'.1 + a.1 ≠ 1) ∧ meet a.1 b.1 ≠ 1) := by
  -- a variable of one of them that is not in the other, if it is not the whole monomial
  have key : ∀ (b b' : Index n) (i : Fin n), b.1 i = 1 → b'.1 i = 0 → b.1 ≠ Pi.single i 1 →
      meet (var (by omega) i : Index n).1 b.1 = 1 ∧
        (b.1 + (var (by omega) i : Index n).1 ≠ 0 ∧ b.1 + (var (by omega) i : Index n).1 ≠ 1) ∧
        meet (var (by omega) i : Index n).1 b'.1 ≠ 1 := by
    intro b b' i hb hb' hbi
    rw [var_coe, meet_single, meet_single, hb, hb']
    refine ⟨by simp [ZMod.val_one], ⟨fun h0 => hbi (eq_of_add_eq_zero h0), fun h1 => ?_⟩, by simp⟩
    · have h2 := congrFun h1 i
      rw [Pi.add_apply, hb, Pi.single_eq_same, Pi.one_apply] at h2
      exact absurd h2 (by decide)
  -- the case of two single variables
  have key' : ∀ (b b' : Index n) (i i' : Fin n), i ≠ i' → b.1 = Pi.single i 1 →
      b'.1 = Pi.single i' 1 → ∃ a : Index n, meet a.1 b.1 = 1 ∧
        (b.1 + a.1 ≠ 0 ∧ b.1 + a.1 ≠ 1) ∧ meet a.1 b'.1 ≠ 1 := by
    intro b b' i i' hii hb hb'
    obtain ⟨m, hm⟩ : ∃ m : Fin n, m ∉ ({i, i'} : Finset (Fin n)) := by
      by_contra h
      push Not at h
      have h1 : (univ : Finset (Fin n)) ⊆ {i, i'} := fun m _ => h m
      have h2 := card_le_card h1
      rw [card_univ, Fintype.card_fin] at h2
      have h3 := card_le_two (a := i) (b := i')
      omega
    rw [mem_insert, mem_singleton, not_or] at hm
    have ha0 : (Pi.single i 1 + Pi.single m 1 : Fin n → ZMod 2) i = 1 := by
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hm.1), add_zero]
    have ha1 : (Pi.single i 1 + Pi.single m 1 : Fin n → ZMod 2) i' = 0 := by
      rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hii), Pi.single_eq_of_ne (Ne.symm hm.2),
        add_zero]
    refine ⟨⟨Pi.single i 1 + Pi.single m 1, fun h => ?_, fun h => ?_⟩, ?_, ?_, ?_⟩
    · rw [h] at ha0
      exact zero_ne_one ha0
    · rw [h] at ha1
      exact one_ne_zero ha1
    · rw [hb, meet_comm, meet_single]
      exact (congrArg ZMod.val ha0).trans (ZMod.val_one 2)
    · rw [hb, ← add_assoc, add_self, zero_add]
      exact (var (by omega) m).2
    · rw [hb', meet_comm, meet_single]
      exact fun h => zero_ne_one ((congrArg ZMod.val ha1).symm.trans h)
  obtain ⟨i, hi⟩ : ∃ i, b.1 i ≠ b'.1 i := by
    by_contra h
    push Not at h
    exact hne (Subtype.ext (funext h))
  -- the other variable
  have other : ∀ (b b' : Index n) (i : Fin n), b.1 i = 1 → b'.1 i = 0 →
      ∃ a : Index n, (meet a.1 b.1 = 1 ∧ (b.1 + a.1 ≠ 0 ∧ b.1 + a.1 ≠ 1) ∧ meet a.1 b'.1 ≠ 1) ∨
      (meet a.1 b'.1 = 1 ∧ (b'.1 + a.1 ≠ 0 ∧ b'.1 + a.1 ≠ 1) ∧ meet a.1 b.1 ≠ 1) := by
    intro b b' i hb hb'
    by_cases hbi : b.1 = Pi.single i 1
    · obtain ⟨i', hi'⟩ : ∃ i', b'.1 i' = 1 := by
        by_contra h
        push Not at h
        exact b'.2.1 (funext fun i' =>
          (ZMod.two_eq_zero_or_one (b'.1 i')).resolve_right (h i'))
      have hii : i ≠ i' := by
        rintro rfl
        rw [hb'] at hi'
        exact zero_ne_one hi'
      have hbi' : b.1 i' = 0 := by rw [hbi, Pi.single_eq_of_ne (Ne.symm hii)]
      by_cases hb'i : b'.1 = Pi.single i' 1
      · obtain ⟨a, ha⟩ := key' b b' i i' hii hbi hb'i
        exact ⟨a, Or.inl ha⟩
      · exact ⟨_, Or.inr (key b' b i' hi' hbi' hb'i)⟩
    · exact ⟨_, Or.inl (key b b' i hb hb' hbi)⟩
  rcases ZMod.two_eq_zero_or_one (b.1 i) with h | h
  · have h' : b'.1 i = 1 := (ZMod.two_eq_zero_or_one (b'.1 i)).resolve_left fun h0 =>
      hi (by rw [h, h0])
    obtain ⟨a, ha⟩ := other b' b i h' h
    exact ⟨a, ha.symm⟩
  · have h' : b'.1 i = 0 := (ZMod.two_eq_zero_or_one (b'.1 i)).resolve_right fun h0 =>
      hi (by rw [h, h0])
    exact other b b' i h h'

/-- A nonzero subspace that is stable under the brackets with all elements contains a
monomial. -/
theorem exists_monomial_mem (hn : 3 ≤ n) {J : Submodule F (Index n → F)}
    (hJ : ∀ x, ∀ y ∈ J, (algebra F n).bracket x y ∈ J) (hne : J ≠ ⊥) :
    ∃ b : Index n, monomial F b ∈ J := by
  classical
  suffices h : ∀ k : ℕ, ∀ x ∈ J, x ≠ 0 → (univ.filter fun b => x b ≠ 0).card = k →
      ∃ b : Index n, monomial F b ∈ J by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff J).1 hne
    exact h _ x hx hx0 rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x hx hx0 hk
  obtain ⟨b, hb⟩ : ∃ b, x b ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  by_cases hone : ∀ b', x b' ≠ 0 → b' = b
  · refine ⟨b, ?_⟩
    have h1 : monomial F b = (x b)⁻¹ • x := by
      funext c
      rw [Pi.smul_apply, smul_eq_mul, monomial]
      by_cases hc : c = b
      · rw [hc, Pi.single_eq_same, inv_mul_cancel₀ hb]
      · rw [Pi.single_eq_of_ne hc, not_not.1 (fun h => hc (hone c h)), mul_zero]
    rw [h1]
    exact J.smul_mem _ hx
  · push Not at hone
    obtain ⟨b', hb', hbb⟩ := hone
    -- a bracket that kills one of the two terms and not the other
    have step : ∀ (a b b' : Index n), x b ≠ 0 → x b' ≠ 0 → meet a.1 b.1 = 1 →
        (b.1 + a.1 ≠ 0 ∧ b.1 + a.1 ≠ 1) → meet a.1 b'.1 ≠ 1 →
        ∃ b : Index n, monomial F b ∈ J := by
      intro a b b' hb hb' hab hmem hab'
      have hval : ∀ (c : Index n) (h : c.1 + a.1 ≠ 0 ∧ c.1 + a.1 ≠ 1),
          (algebra F n).bracket (monomial F a) x c = coeff F a.1 (c.1 + a.1) * x ⟨_, h⟩ :=
        fun c h => by rw [bracket_monomial_apply, dif_pos h]
      have hcancel : ∀ c : Fin n → ZMod 2, c + a.1 + a.1 = c := fun c => by
        rw [add_assoc, add_self, add_zero]
      refine ih _ ?_ _ (hJ (monomial F a) x hx) (fun h0 => ?_) rfl
      · rw [← hk]
        refine lt_of_le_of_lt (card_le_card_of_injOn
          (fun c => if h : c.1 + a.1 ≠ 0 ∧ c.1 + a.1 ≠ 1 then ⟨_, h⟩ else c)
          (t := (univ.filter fun b => x b ≠ 0).erase b') ?_ ?_)
          (card_erase_lt_of_mem (mem_filter.2 ⟨mem_univ _, hb'⟩))
        · intro c hc
          have hc' := (mem_filter.1 hc).2
          rw [bracket_monomial_apply] at hc'
          split_ifs at hc' with h
          · simp only [dif_pos h]
            refine mem_coe.2 (mem_erase.2 ⟨fun h1 => hab' ?_,
              mem_filter.2 ⟨mem_univ _, right_ne_zero_of_mul hc'⟩⟩)
            have h2 := left_ne_zero_of_mul hc'
            rw [coeff] at h2
            rw [← h1]
            by_contra h3
            exact h2 (if_neg h3)
          · exact absurd rfl hc'
        · intro c hc c' hc' hcc
          have h : ∀ c ∈ univ.filter fun c => (algebra F n).bracket (monomial F a) x c ≠ 0,
              c.1 + a.1 ≠ 0 ∧ c.1 + a.1 ≠ 1 := by
            intro c hc
            by_contra h
            refine (mem_filter.1 hc).2 ?_
            rw [bracket_monomial_apply, dif_neg h]
          simp only [dif_pos (h c hc), dif_pos (h c' hc')] at hcc
          exact Subtype.ext (add_right_cancel (congrArg Subtype.val hcc))
      · have h1 := congrFun h0 ⟨b.1 + a.1, hmem⟩
        have h2 : (b.1 + a.1) + a.1 ≠ 0 ∧ (b.1 + a.1) + a.1 ≠ 1 := by
          rw [hcancel]
          exact b.2
        rw [hval ⟨b.1 + a.1, hmem⟩ h2, Pi.zero_apply] at h1
        have h3 : (⟨(b.1 + a.1) + a.1, h2⟩ : Index n) = b := Subtype.ext (hcancel b.1)
        rw [h3, hcancel, coeff, if_pos hab] at h1
        exact (mul_ne_zero (sgn_ne_zero _) hb) h1
    obtain ⟨a, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := exists_separating hn b b' (Ne.symm hbb)
    · exact step a b b' hb hb' h1 h2 h3
    · exact step a b' b hb' hb h1 h2 h3

/-- If a stable subspace contains `ξ^b`, it contains `ξ^(a + b)` whenever `ξ^a` and `ξ^b` have
exactly one common variable. -/
theorem monomial_add_mem {J : Submodule F (Index n → F)}
    (hJ : ∀ x, ∀ y ∈ J, (algebra F n).bracket x y ∈ J) (a b c : Index n) (hb : monomial F b ∈ J)
    (hab : meet a.1 b.1 = 1) (hc : a.1 + b.1 = c.1) : monomial F c ∈ J := by
  have h : a.1 + b.1 ≠ 0 ∧ a.1 + b.1 ≠ 1 := by
    rw [hc]
    exact c.2
  have h1 := J.smul_mem (sgn F (inversions a.1 b.1)) (hJ (monomial F a) _ hb)
  rw [bracket_monomial_monomial a b h hab, smul_smul, sgn_mul_self, one_smul] at h1
  rwa [show c = ⟨a.1 + b.1, h⟩ from Subtype.ext hc.symm]

/-- A stable subspace that contains a monomial contains a variable. -/
theorem exists_var_mem (hn : 2 ≤ n) {J : Submodule F (Index n → F)}
    (hJ : ∀ x, ∀ y ∈ J, (algebra F n).bracket x y ∈ J) (b : Index n) (hb : monomial F b ∈ J) :
    ∃ i, monomial F (var hn i) ∈ J := by
  suffices h : ∀ k : ℕ, ∀ b : Index n, size b.1 = k → monomial F b ∈ J →
      ∃ i, monomial F (var hn i) ∈ J from h _ b rfl hb
  intro k
  induction k with
  | zero => exact fun b h _ => absurd (size_eq_zero h) b.2.1
  | succ k ih =>
    intro b hk hb
    obtain ⟨i, hi⟩ : ∃ i, b.1 i = 1 := by
      by_contra h
      push Not at h
      exact b.2.1 (funext fun i => (ZMod.two_eq_zero_or_one (b.1 i)).resolve_right (h i))
    have hm : meet (var hn i).1 b.1 = 1 := by
      rw [var_coe, meet_single, hi, ZMod.val_one]
    by_cases hbi : b = var hn i
    · exact ⟨i, hbi ▸ hb⟩
    · have h : (var hn i).1 + b.1 ≠ 0 ∧ (var hn i).1 + b.1 ≠ 1 :=
        ⟨fun h0 => hbi (Subtype.ext (eq_of_add_eq_zero h0).symm), add_ne_one hm⟩
      refine ih ⟨_, h⟩ ?_ (monomial_add_mem hJ _ b ⟨_, h⟩ hb hm rfl)
      have h1 := size_add (var hn i).1 b.1
      rw [hm, hk, var_coe, size_single] at h1
      simp only [var_coe]
      omega

/-- A stable subspace of `H(n)`, `n ≥ 4`, that is not zero is everything. -/
theorem eq_top_of_ne_bot (hn : 4 ≤ n) {J : Submodule F (Index n → F)}
    (hJ : ∀ x, ∀ y ∈ J, (algebra F n).bracket x y ∈ J) (hne : J ≠ ⊥) : J = ⊤ := by
  have h2 : 2 ≤ n := by omega
  obtain ⟨b, hb⟩ := exists_monomial_mem (by omega) hJ hne
  obtain ⟨p, hp⟩ := exists_var_mem h2 hJ b hb
  -- two variables and a third
  have hpair : ∀ i j : Fin n, i ≠ j → (Pi.single i 1 + Pi.single j 1 : Fin n → ZMod 2) ≠ 0 ∧
      (Pi.single i 1 + Pi.single j 1 : Fin n → ZMod 2) ≠ 1 := by
    intro i j hij
    have hm : meet (Pi.single i 1 : Fin n → ZMod 2) (Pi.single j 1) = 0 := by
      rw [meet_single, Pi.single_eq_of_ne hij, ZMod.val_zero]
    have h1 := size_add (Pi.single i 1 : Fin n → ZMod 2) (Pi.single j 1)
    rw [hm, size_single, size_single] at h1
    constructor
    · intro h
      rw [h, size_zero] at h1
      omega
    · intro h
      rw [h, size_one] at h1
      omega
  have hvar : ∀ q, monomial F (var h2 q) ∈ J := by
    intro q
    by_cases hq : p = q
    · rwa [← hq]
    · refine monomial_add_mem hJ ⟨_, hpair p q hq⟩ (var h2 p) (var h2 q) hp ?_ ?_
      · rw [meet_comm, var_coe, meet_single]
        simp [Pi.single_eq_of_ne hq, ZMod.val_one]
      · change Pi.single p 1 + Pi.single q 1 + Pi.single p 1 = Pi.single q 1
        rw [add_right_comm, add_self, zero_add]
  -- all monomials that miss two variables
  have hmiss : ∀ (a : Index n) (i : Fin n), a.1 i = 0 → a.1 + Pi.single i 1 ≠ 1 →
      monomial F a ∈ J := by
    intro a i hi h1
    refine monomial_add_mem hJ ⟨a.1 + Pi.single i 1, fun h0 => ?_, h1⟩ (var h2 i) a (hvar i) ?_ ?_
    · have h3 := congrFun h0 i
      rw [Pi.add_apply, hi, Pi.single_eq_same, zero_add] at h3
      exact one_ne_zero h3
    · rw [meet_comm, var_coe, meet_single]
      simp [hi, ZMod.val_one]
    · rw [var_coe, add_assoc, add_self, add_zero]
  have hall : ∀ a : Index n, monomial F a ∈ J := by
    intro a
    obtain ⟨i, hi⟩ : ∃ i, a.1 i = 0 := by
      by_contra h
      push Not at h
      exact a.2.2 (funext fun i => (ZMod.two_eq_zero_or_one (a.1 i)).resolve_left (h i))
    by_cases h1 : a.1 + Pi.single i 1 = 1
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
        by_contra h
        push Not at h
        have h3 : (univ : Finset (Fin n)) ⊆ {i} := fun j _ => mem_singleton.2 (h j)
        have h4 := card_le_card h3
        rw [card_univ, Fintype.card_fin, card_singleton] at h4
        omega
      have hb0 : monomial F (⟨_, hpair i j (Ne.symm hj)⟩ : Index n) ∈ J := by
        obtain ⟨k, hk⟩ : ∃ k : Fin n, k ∉ ({i, j} : Finset (Fin n)) := by
          by_contra h
          push Not at h
          have h3 : (univ : Finset (Fin n)) ⊆ {i, j} := fun m _ => h m
          have h4 := card_le_card h3
          rw [card_univ, Fintype.card_fin] at h4
          have h5 := card_le_two (a := i) (b := j)
          omega
        rw [mem_insert, mem_singleton, not_or] at hk
        have h0 : (Pi.single i 1 + Pi.single j 1 : Fin n → ZMod 2) k = 0 := by
          rw [Pi.add_apply, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2, add_zero]
        refine hmiss _ k h0 fun h3 => ?_
        have h4 := size_add (Pi.single i 1 : Fin n → ZMod 2) (Pi.single j 1)
        have h5 := size_add (Pi.single i 1 + Pi.single j 1 : Fin n → ZMod 2) (Pi.single k 1)
        have h6 := congrArg size h3
        rw [size_one] at h6
        rw [size_single, size_single] at h4
        rw [size_single, h6] at h5
        omega
      have hc : (1 + Pi.single j 1 : Fin n → ZMod 2) ≠ 0 ∧
          (1 + Pi.single j 1 : Fin n → ZMod 2) ≠ 1 := by
        constructor
        · intro h3
          have h4 := congrFun h3 i
          rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hj), add_zero] at h4
          exact one_ne_zero h4
        · intro h3
          have h4 := congrFun h3 j
          rw [Pi.add_apply, Pi.single_eq_same, Pi.one_apply] at h4
          exact absurd h4 (by decide)
      refine monomial_add_mem hJ ⟨_, hc⟩ _ a hb0 ?_ ?_
      · have h3 := meet_add (1 + Pi.single j 1 : Fin n → ZMod 2) (Pi.single i 1) (Pi.single j 1)
        rw [meet_comm _ (Pi.single i 1), meet_comm _ (Pi.single j 1), meet_single, meet_single,
          Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hj), Pi.single_eq_same] at h3
        have h4 : ((1 : Fin n → ZMod 2) i + 0).val = 1 := rfl
        have h5 : ((1 : Fin n → ZMod 2) j + 1).val = 0 := rfl
        rw [h4, h5] at h3
        change meet (1 + Pi.single j 1 : Fin n → ZMod 2) (Pi.single i 1 + Pi.single j 1) = 1
        omega
      · change 1 + Pi.single j 1 + (Pi.single i 1 + Pi.single j 1) = a.1
        calc 1 + Pi.single j 1 + (Pi.single i 1 + Pi.single j 1)
            = a.1 + Pi.single i 1 + Pi.single j 1 + (Pi.single i 1 + Pi.single j 1) := by rw [h1]
          _ = a.1 + (Pi.single i 1 + Pi.single i 1) + (Pi.single j 1 + Pi.single j 1) := by abel
          _ = a.1 := by rw [add_self, add_self, add_zero, add_zero]
    · exact hmiss a i hi h1
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ a, x a • monomial F a := by
    funext c
    simp [monomial, Finset.sum_apply, Pi.single_apply]
  rw [hx]
  exact J.sum_mem fun a _ => J.smul_mem _ (hall a)

/-- The Hamiltonian Lie superalgebra `H(n)` is simple for `n ≥ 4`. -/
theorem isSimple (hn : 4 ≤ n) : (algebra F n).IsSimple := by
  constructor
  · have h2 : 2 ≤ n := by omega
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    have hm : meet (Pi.single i 1 : Fin n → ZMod 2) (Pi.single j 1) = 0 := by
      rw [meet_single, Pi.single_eq_of_ne hij, ZMod.val_zero]
    have h1 := size_add (Pi.single i 1 : Fin n → ZMod 2) (Pi.single j 1)
    rw [hm, size_single, size_single] at h1
    let b : Index n := ⟨Pi.single i 1 + Pi.single j 1, fun h => by
      rw [h, size_zero] at h1
      omega, fun h => by
      rw [h, size_one] at h1
      omega⟩
    have hb : (var h2 i).1 + b.1 = (var h2 j).1 := by
      change Pi.single i 1 + (Pi.single i 1 + Pi.single j 1) = Pi.single j 1
      rw [← add_assoc, add_self, zero_add]
    refine ⟨monomial F (var h2 i), monomial F b, fun h => ?_⟩
    have h3 := bracket_monomial_monomial (F := F) (var h2 i) b (hb ▸ (var h2 j).2) (by
      rw [var_coe, meet_single]
      change ((Pi.single i 1 + Pi.single j 1 : Fin n → ZMod 2) i).val = 1
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij]
      rfl)
    rw [h] at h3
    have h4 := congrFun h3 ⟨_, hb ▸ (var h2 j).2⟩
    rw [Pi.smul_apply, monomial, Pi.single_eq_same, smul_eq_mul, mul_one] at h4
    exact sgn_ne_zero _ h4.symm
  · intro I hI
    by_cases h : I = ⊥
    · exact Or.inl h
    · exact Or.inr (eq_top_of_ne_bot hn hI.2 h)

/-! ### The invariant form -/

/-- The exponent of the complementary monomial. -/
def compl (a : Index n) : Index n :=
  ⟨1 + a.1, fun h => a.2.2 (eq_of_add_eq_zero h).symm, fun h => a.2.1 (by
    have h1 := congrArg (fun x => 1 + x) h
    simp only [← add_assoc, add_self, zero_add] at h1
    exact h1)⟩

/-- The Gram matrix of the form `∫ f g` on the monomials. -/
def gram (F : Type*) [Field F] (n : ℕ) : Matrix (Index n) (Index n) F := fun a b =>
  if a.1 + b.1 = 1 then sgn F (inversions a.1 b.1) else 0

/-- Complementary monomials have no variable in common. -/
theorem meet_eq_zero {a b : Fin n → ZMod 2} (h : a + b = 1) : meet a b = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have h3 : a i + b i = 1 := congrFun h i
  have key : ∀ x y : ZMod 2, x + y = 1 → (x * y).val = 0 := by decide
  exact key _ _ h3

/-- Two monomials have product `± ξ_1 ⋯ ξ_n` exactly when they are complementary. -/
theorem compl_eq_iff (a b : Index n) : a.1 + b.1 = 1 ↔ b = compl a := by
  constructor
  · intro h
    exact Subtype.ext (eq_add_of_add_eq h)
  · rintro rfl
    change a.1 + (1 + a.1) = 1
    rw [add_left_comm, add_self, add_zero]

/-- The Gram matrix has one entry in each row, a sign, so it is invertible. -/
theorem det_gram_ne_zero : (gram F n).det ≠ 0 := by
  have h : gram F n * (gram F n).transpose = 1 := by
    ext a b
    rw [Matrix.mul_apply, sum_eq_single (compl a)]
    · rw [Matrix.transpose_apply, gram, gram, if_pos ((compl_eq_iff a _).2 rfl)]
      by_cases hab : a = b
      · rw [← hab, if_pos ((compl_eq_iff a _).2 rfl), sgn_mul_self, Matrix.one_apply_eq]
      · rw [if_neg, mul_zero, Matrix.one_apply_ne hab]
        intro h1
        refine hab (Subtype.ext ?_)
        have h2 := ((compl_eq_iff a _).2 rfl).trans h1.symm
        exact add_right_cancel h2
    · intro c _ hc
      rw [gram, if_neg (fun h1 => hc ((compl_eq_iff a c).1 h1)), zero_mul]
    · exact fun h1 => absurd (mem_univ _) h1
  intro h0
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-- The value of the form on the bracket of two monomials and a third one. -/
theorem sum_coeff_mul_gram (a b c : Index n) :
    ∑ m : Index n, (if a.1 + b.1 = m.1 then coeff F a.1 b.1 else 0) * gram F n m c =
      if a.1 + b.1 + c.1 = 1 then coeff F a.1 b.1 * sgn F (inversions (a.1 + b.1) c.1) else 0 := by
  by_cases h : a.1 + b.1 + c.1 = 1
  · have h1 : a.1 + b.1 = (compl c).1 := eq_add_of_add_eq ((add_comm _ _).trans h)
    rw [if_pos h, sum_eq_single (compl c)]
    · rw [if_pos h1, gram, ← h1, if_pos h]
    · intro m _ hm
      rw [if_neg (fun h2 => hm (Subtype.ext (h2.symm.trans h1))), zero_mul]
    · exact fun h1 => absurd (mem_univ _) h1
  · rw [if_neg h]
    refine sum_eq_zero fun m _ => ?_
    by_cases hm : a.1 + b.1 = m.1
    · have h1 : gram F n m c = 0 := if_neg (fun h1 => h (by rw [hm, h1]))
      rw [h1, mul_zero]
    · rw [if_neg hm, zero_mul]

/-- The value of the form on a monomial and the bracket of two others. -/
theorem sum_coeff_mul_gram' (a b c : Index n) :
    ∑ m : Index n, (if b.1 + c.1 = m.1 then coeff F b.1 c.1 else 0) * gram F n a m =
      if a.1 + b.1 + c.1 = 1 then coeff F b.1 c.1 * sgn F (inversions a.1 (b.1 + c.1)) else 0 := by
  by_cases h : a.1 + b.1 + c.1 = 1
  · have h1 : b.1 + c.1 = (compl a).1 := eq_add_of_add_eq ((add_assoc _ _ _).symm.trans h)
    rw [if_pos h, sum_eq_single (compl a)]
    · rw [if_pos h1, gram, ← h1, ← add_assoc, if_pos h]
    · intro m _ hm
      rw [if_neg (fun h2 => hm (Subtype.ext (h2.symm.trans h1))), zero_mul]
    · exact fun h1 => absurd (mem_univ _) h1
  · rw [if_neg h]
    refine sum_eq_zero fun m _ => ?_
    by_cases hm : b.1 + c.1 = m.1
    · have h1 : gram F n a m = 0 := if_neg (fun h1 => h (by rw [add_assoc, hm, h1]))
      rw [h1, mul_zero]
    · rw [if_neg hm, zero_mul]

/-- **The Hamiltonian Lie superalgebra in an even number of variables carries a non-degenerate
even supersymmetric invariant form**, the coefficient of the product of all the variables in the
product of two functions. -/
theorem isMetrized (hn : Even n) :
    (algebra F n).IsMetrized (Matrix.toBilin' (gram F n)) := by
  have hone : parity (1 : Fin n → ZMod 2) = 0 := by
    rw [parity]
    simp only [Pi.one_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact (ZMod.natCast_eq_zero_iff_even).2 hn
  refine (constants F n).isMetrized (gram F n) det_gram_ne_zero (fun a b h => ?_) (fun a b => ?_)
    fun a b c => ?_
  · refine if_neg fun h1 => h ?_
    have h2 := congrArg parity h1
    rw [parity_add, hone] at h2
    exact CharTwo.add_eq_zero.1 h2
  · rw [neg_one_pow_val_mul, gram, gram, add_comm b.1 a.1]
    split_ifs with h
    · change _ = sgn F (parity a.1 * parity b.1) * _
      rw [inversions_comm a.1 b.1, meet_eq_zero h, Nat.cast_zero, add_zero, sgn_add]
      linear_combination (-sgn F (inversions a.1 b.1)) *
        sgn_mul_self (F := F) (parity a.1 * parity b.1)
    · rw [mul_zero]
  · change ∑ m : Index n, (if a.1 + b.1 = m.1 then coeff F a.1 b.1 else 0) * gram F n m c =
      ∑ m : Index n, (if b.1 + c.1 = m.1 then coeff F b.1 c.1 else 0) * gram F n a m
    rw [sum_coeff_mul_gram, sum_coeff_mul_gram']
    split_ifs with h
    · have hm : meet a.1 b.1 = meet b.1 c.1 := by
        refine sum_congr rfl fun i _ => ?_
        have h3 : a.1 i + b.1 i + c.1 i = 1 := congrFun h i
        have key : ∀ x y z : ZMod 2, x + y + z = 1 → (x * y).val = (y * z).val := by decide
        exact key _ _ _ h3
      rw [coeff, coeff, hm]
      split_ifs
      · rw [inversions_add_left, inversions_add_right, sgn_add, sgn_add]
        ring
      · rw [zero_mul, zero_mul]
    · rfl

/-! ### The even part is not reductive -/

/-- A monomial of `H(n)` does not have all the variables. -/
theorem size_lt (a : Index n) : size a.1 < n := by
  have h := size_add a.1 (compl a).1
  have h1 : a.1 + (compl a).1 = 1 := (compl_eq_iff a _).2 rfl
  rw [meet_eq_zero h1, h1, size_one] at h
  have h2 : size (compl a).1 ≠ 0 := fun h3 => (compl a).2.1 (size_eq_zero h3)
  omega

/-- The parity of a monomial is its number of variables modulo two. -/
theorem cast_size (a : Fin n → ZMod 2) : (size a : ZMod 2) = parity a := by
  rw [size, Nat.cast_sum]
  exact sum_congr rfl fun i _ => ZMod.natCast_zmod_val _

/-- An even monomial has an even number of variables. -/
theorem even_size {a : Fin n → ZMod 2} (h : parity a = 0) : size a % 2 = 0 := by
  rw [← cast_size, ZMod.natCast_eq_zero_iff_even] at h
  exact Nat.even_iff.1 h

section NotReductive

variable [CharZero F]

/-- The even elements of `H(n)`, `n` even, that are combinations of the monomials with all but two
of the variables form an ideal of the even part. -/
def topIdeal (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    LieIdeal F ((algebra F n).part 0) where
  carrier := {x | ∀ a : Index n, size a.1 + 2 ≠ n → (x : Index n → F) a = 0}
  add_mem' := fun {x y} hx hy a ha => by
    change (x : Index n → F) a + (y : Index n → F) a = 0
    rw [hx a ha, hy a ha, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c x hx a ha => by
    change c * (x : Index n → F) a = 0
    rw [hx a ha, mul_zero]
  lie_mem := fun {y x} hx c hc => by
    change ∑ a : Index n, ∑ b : Index n, (y : Index n → F) a * (x : Index n → F) b *
      (if a.1 + b.1 = c.1 then coeff F a.1 b.1 else 0) = 0
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    by_cases ha : parity a.1 = 0
    · by_cases hb : size b.1 + 2 = n
      · by_cases hab : a.1 + b.1 = c.1
        · by_cases hm : meet a.1 b.1 = 1
          · exfalso
            have h1 := size_add a.1 b.1
            rw [hab, hm] at h1
            have h2 := size_lt c
            have h3 := even_size ha
            have h4 : size a.1 ≠ 0 := fun h4 => a.2.1 (size_eq_zero h4)
            omega
          · rw [if_pos hab, coeff, if_neg hm, mul_zero]
        · rw [if_neg hab, mul_zero]
      · have h1 : (x : Index n → F) b = 0 := hx b hb
        rw [h1, mul_zero, zero_mul]
    · have h1 : (y : Index n → F) a = 0 := y.2 a ha
      rw [h1, zero_mul, zero_mul]

/-- A pair of variables, as an exponent. -/
theorem pair_mem (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (Pi.single i 1 + Pi.single j 1 : Fin n → ZMod 2) ≠ 0 ∧
      (Pi.single i 1 + Pi.single j 1 : Fin n → ZMod 2) ≠ 1 := by
  have h := size_pair hij
  constructor
  · intro h1
    rw [h1, size_zero] at h
    omega
  · intro h1
    rw [h1, size_one] at h
    omega

/-- **The even part of the Hamiltonian Lie superalgebra in an even number `n ≥ 6` of variables is
not reductive**: the monomials with all but two of the variables span an abelian ideal of it that
is not central. -/
theorem not_hasCentralRadical (hn : Even n) (h6 : 6 ≤ n) :
    ¬LieAlgebra.HasCentralRadical F ((algebra F n).part 0) := by
  intro h
  have hab : IsLieAbelian (topIdeal F n) := by
    refine ⟨fun x y => Subtype.ext (Subtype.ext (funext fun c => ?_))⟩
    change ∑ a : Index n, ∑ b : Index n, (x.1 : Index n → F) a * (y.1 : Index n → F) b *
      (if a.1 + b.1 = c.1 then coeff F a.1 b.1 else 0) = 0
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    by_cases ha : size a.1 + 2 = n
    · by_cases hb : size b.1 + 2 = n
      · by_cases hab : a.1 + b.1 = c.1
        · by_cases hm : meet a.1 b.1 = 1
          · exfalso
            have h1 := size_add a.1 b.1
            rw [hab, hm] at h1
            have h2 := size_lt c
            omega
          · rw [if_pos hab, coeff, if_neg hm, mul_zero]
        · rw [if_neg hab, mul_zero]
      · have h1 : (y.1 : Index n → F) b = 0 := y.2 b hb
        rw [h1, mul_zero, zero_mul]
    · have h1 : (x.1 : Index n → F) a = 0 := x.2 a ha
      rw [h1, zero_mul, zero_mul]
  have hle : topIdeal F n ≤ LieAlgebra.center F ((algebra F n).part 0) := by
    rw [← h.radical_eq_center]
    exact (LieAlgebra.LieIdeal.solvable_iff_le_radical F _ _).1 inferInstance
  -- the monomial that misses the variables `j` and `k`, and the monomial `ξ_i ξ_j`
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hik : i ≠ k := by simp [i, k, Fin.ext_iff]
  have hjk : j ≠ k := by simp [j, k, Fin.ext_iff]
  let a : Index n := ⟨_, pair_mem (by omega) hij⟩
  let b : Index n := compl ⟨_, pair_mem (by omega) hjk⟩
  have hbi : b.1 i = 1 := by
    change (1 : ZMod 2) + ((Pi.single j 1 : Fin n → ZMod 2) i +
      (Pi.single k 1 : Fin n → ZMod 2) i) = 1
    rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik, add_zero, add_zero]
  have hbj : b.1 j = 0 := by
    change (1 : ZMod 2) + ((Pi.single j 1 : Fin n → ZMod 2) j +
      (Pi.single k 1 : Fin n → ZMod 2) j) = 0
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hjk]
    rfl
  have hm : meet a.1 b.1 = 1 := by
    have h1 := meet_add b.1 (Pi.single i 1) (Pi.single j 1)
    rw [meet_comm _ (Pi.single i 1), meet_comm _ (Pi.single j 1), meet_single, meet_single, hbi,
      hbj, ZMod.val_one, ZMod.val_zero, meet_comm] at h1
    change meet (Pi.single i 1 + Pi.single j 1 : Fin n → ZMod 2) b.1 = 1
    omega
  have hsb : size b.1 + 2 = n := by
    have h1 := size_add (Pi.single j 1 + Pi.single k 1 : Fin n → ZMod 2) b.1
    have h2 : (Pi.single j 1 + Pi.single k 1 : Fin n → ZMod 2) + b.1 = 1 :=
      (compl_eq_iff ⟨_, pair_mem (by omega) hjk⟩ b).2 rfl
    rw [meet_eq_zero h2, h2, size_one, size_pair hjk] at h1
    omega
  have ha0 : monomial F a ∈ (algebra F n).part 0 := by
    have h1 := (constants F n).single_mem_part a 1
    have h2 : (constants F n).p a = 0 := by
      change parity a.1 = 0
      rw [← cast_size, size_pair hij]
      rfl
    rwa [h2] at h1
  have hb0 : monomial F b ∈ (algebra F n).part 0 := by
    have h1 := (constants F n).single_mem_part b 1
    have h2 : (constants F n).p b = 0 := by
      change parity b.1 = 0
      rw [← cast_size, ZMod.natCast_eq_zero_iff_even]
      rw [← hsb] at hn
      exact (Nat.even_add.1 hn).2 even_two
    rwa [h2] at h1
  have hbt : (⟨monomial F b, hb0⟩ : (algebra F n).part 0) ∈ topIdeal F n := by
    intro c hc
    refine Pi.single_eq_of_ne ?_ 1
    rintro rfl
    exact hc hsb
  have hzero := (LieModule.mem_maxTrivSubmodule _ _ _ _).1 (hle hbt) ⟨monomial F a, ha0⟩
  have hzero' : (algebra F n).bracket (monomial F a) (monomial F b) = 0 :=
    congrArg Subtype.val hzero
  have hab' : a.1 + b.1 ≠ 0 ∧ a.1 + b.1 ≠ 1 := by
    refine ⟨fun h1 => ?_, add_ne_one hm⟩
    have h2 := congrArg size (eq_of_add_eq_zero h1)
    rw [size_pair hij] at h2
    omega
  rw [bracket_monomial_monomial a b hab' hm] at hzero'
  have h4 := congrFun hzero' ⟨_, hab'⟩
  rw [Pi.smul_apply, monomial, Pi.single_eq_same, smul_eq_mul, mul_one] at h4
  exact sgn_ne_zero _ h4

end NotReductive

end Hamiltonian

end ComparisonTheorems.BasicClassical
