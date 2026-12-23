/-
The Jones state sum of a planar diagram only contains powers of `t ^ (1 / 2)` of one parity.
-/
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.LinkPoly.JonesBridge
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Data.ZMod.Basic

/-!
# Integrality of the Jones polynomial

The Jones polynomial of an oriented link is a Laurent polynomial in `t ^ (1 / 2)`.  For a link
with an odd number of components, in particular for a knot, it is a Laurent polynomial in `t`;
for a link with an even number of components it is `t ^ (1 / 2)` times a Laurent polynomial in
`t`.  This file proves it for the state sum
`(-1) ^ n * x ^ p * x⁻¹ ^ (2 * m) * ∑ x ^ b * (-x - x⁻¹) ^ (c - 1)` in `x = t ^ (1 / 2)` of a
planar code with `k ≥ 1` components (`n` crossings, `p` positive, `m` negative; a state with `b`
crossings `B`-smoothed and `c` circles): on a planar oriented diagram `c + b + p` has the parity
of `k` for every state, so that every term of the sum has the parity of `k - 1`.  The state sum is
written out in every statement: the file does not import the file that names it, so that the tests
of that definition can use these lemmas.

* `LinkPoly.jonesSum_neg`: for a unit `x` of any commutative ring, the state sum at `-x` is
  `(-1) ^ (k - 1)` times the state sum at `x`.
* `LinkPoly.jonesSum_mem_gradeBy`, `LinkPoly.jonesSum_coeff_eq_zero`: in the Laurent polynomial
  given by the state sum, the coefficient of `T ^ j` vanishes unless `j` has the parity of
  `k - 1`.
* `LinkPoly.jonesSum_coeff_eq_zero_of_odd`, `LinkPoly.exists_eval₂_eq_jonesSum`: for a planar
  diagram of a knot the state sum has no odd powers of `T`, and it is obtained from a Laurent
  polynomial `W` by substituting `T ^ 2` for the variable.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- **The Jones state sum at `-x`.**  Let `x` be a unit of a commutative ring and `D` a planar
oriented code with `k ≥ 1` components.  The Jones state sum at `-x` is `(-1) ^ (k - 1)` times the
Jones state sum at `x`: for a link with an odd number of components the state sum is an even
function of `x = t ^ (1 / 2)`, for an even number of components it is an odd function.  The sums
are written out. -/
theorem jonesSum_neg {R : Type*} [CommRing R] (x : Rˣ) {D : PD} (h : D.IsPlanar)
    (hk : 0 < D.numComponentsB) (o : D.Orientation) :
    (-1) ^ D.numCrossings *
        ((-x : Rˣ) : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        (((-x)⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, ((-x : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-((-x : Rˣ) : R) - (((-x)⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1) =
      (-1) ^ (D.numComponentsB - 1) *
        ((-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
          ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
          ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
            (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1)) := by
  have hinv : ((-x)⁻¹ : Rˣ) = -x⁻¹ := inv_neg
  rw [hinv, Units.val_neg, Units.val_neg]
  generalize (x : R) = X
  generalize ((x⁻¹ : Rˣ) : R) = Y
  have hterm : ∀ s : D.State,
      (-X) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
          ((-X) ^ (Finset.univ.filter fun c => s c = true).card *
            (- -X - -Y) ^ (D.numCircles s - 1)) =
        (-1) ^ (D.numComponentsB - 1) *
          (X ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
            (X ^ (Finset.univ.filter fun c => s c = true).card *
              (-X - Y) ^ (D.numCircles s - 1))) := by
    intro s
    have hc := D.one_le_numCircles hk s
    have hpar := h.numCircles_parity o s
    have hsign : (-1 : R) ^ ((Finset.univ.filter fun c => D.sign o c = 1).card +
        ((Finset.univ.filter fun c => s c = true).card + (D.numCircles s - 1))) =
        (-1) ^ (D.numComponentsB - 1) := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (D.numComponentsB - 1)]
      congr 1
      omega
    have e1 : (- -X - -Y) = -(-X - Y) := by ring
    rw [e1, neg_pow X, neg_pow X, neg_pow (-X - Y), ← hsign, pow_add, pow_add]
    ring
  have hsum : (-X) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
      ∑ s : D.State, (-X) ^ (Finset.univ.filter fun c => s c = true).card *
        (- -X - -Y) ^ (D.numCircles s - 1) =
      (-1) ^ (D.numComponentsB - 1) * (X ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ∑ s : D.State, X ^ (Finset.univ.filter fun c => s c = true).card *
          (-X - Y) ^ (D.numCircles s - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => hterm s
  rw [Even.neg_pow (even_two_mul _)]
  calc (-1) ^ D.numCrossings * (-X) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        Y ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (-X) ^ (Finset.univ.filter fun c => s c = true).card *
          (- -X - -Y) ^ (D.numCircles s - 1)
      = (-1) ^ D.numCrossings * Y ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
          ((-X) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
            ∑ s : D.State, (-X) ^ (Finset.univ.filter fun c => s c = true).card *
              (- -X - -Y) ^ (D.numCircles s - 1)) := by ring
    _ = _ := by
      rw [hsum]
      ring

/-- **The parity of the exponents of the Jones state sum.**  For a planar oriented code with
`k ≥ 1` components, the Laurent polynomial given by the Jones state sum lies in the part of the
ring of Laurent polynomials spanned by the powers `T ^ j` with `j` congruent to `k - 1` modulo
two.  The sum is written out. -/
theorem jonesSum_mem_gradeBy {D : PD} (h : D.IsPlanar) (hk : 0 < D.numComponentsB)
    (o : D.Orientation) :
    ((-1) ^ D.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D.numCircles s - 1)) ∈
      AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 2))
        ((D.numComponentsB - 1 : ℕ) : ZMod 2) := by
  -- membership in a graded piece, with the degree written as a natural number
  have hcongr : ∀ {P : ℤ[T;T⁻¹]} {a b : ℕ},
      P ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 2)) (a : ZMod 2) → a % 2 = b % 2 →
      P ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 2)) (b : ZMod 2) := by
    intro P a b hP hab
    rwa [← (ZMod.natCast_eq_natCast_iff' a b 2).mpr hab]
  have hpow : ∀ {P : ℤ[T;T⁻¹]} {a : ℕ} (e : ℕ),
      P ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 2)) (a : ZMod 2) →
      P ^ e ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 2)) ((e * a : ℕ) : ZMod 2) := by
    intro P a e hP
    have := SetLike.pow_mem_graded e hP
    rwa [nsmul_eq_mul, ← Nat.cast_mul] at this
  have hmul : ∀ {P Q : ℤ[T;T⁻¹]} {a b : ℕ},
      P ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 2)) (a : ZMod 2) →
      Q ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 2)) (b : ZMod 2) →
      P * Q ∈ AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 2)) ((a + b : ℕ) : ZMod 2) := by
    intro P Q a b hP hQ
    have := SetLike.mul_mem_graded hP hQ
    rwa [← Nat.cast_add] at this
  have hT1 : (T 1 : ℤ[T;T⁻¹]) ∈
      AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 2)) ((1 : ℕ) : ZMod 2) := by
    have := AddMonoidAlgebra.single_mem_gradeBy (R := ℤ) (Int.castAddHom (ZMod 2)) (1 : ℤ) (1 : ℤ)
    have e : (Int.castAddHom (ZMod 2)) (1 : ℤ) = ((1 : ℕ) : ZMod 2) := by simp
    rw [e] at this
    exact this
  have hT2 : (T (-1) : ℤ[T;T⁻¹]) ∈
      AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 2)) ((1 : ℕ) : ZMod 2) := by
    have := AddMonoidAlgebra.single_mem_gradeBy (R := ℤ) (Int.castAddHom (ZMod 2)) (-1 : ℤ) (1 : ℤ)
    have e : (Int.castAddHom (ZMod 2)) (-1 : ℤ) = ((1 : ℕ) : ZMod 2) := by simp
    rw [e] at this
    exact this
  have hone : (-1 : ℤ[T;T⁻¹]) ∈
      AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 2)) ((0 : ℕ) : ZMod 2) := by
    have := SetLike.one_mem_graded
      (AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 2)) : ZMod 2 → Submodule ℤ ℤ[T;T⁻¹])
    rw [Nat.cast_zero]
    exact neg_mem this
  have hdelta : (-T 1 - T (-1) : ℤ[T;T⁻¹]) ∈
      AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 2)) ((1 : ℕ) : ZMod 2) :=
    sub_mem (neg_mem hT1) hT2
  have hu : (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hu' : ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [unit_T_inv]
    exact IsUnit.unit_spec _
  rw [hu, hu']
  -- all terms of the sum have the same parity
  have hsum : (∑ s : D.State, (T 1 : ℤ[T;T⁻¹]) ^ (Finset.univ.filter fun c => s c = true).card *
      (-T 1 - T (-1)) ^ (D.numCircles s - 1)) ∈
      AddMonoidAlgebra.gradeBy ℤ (Int.castAddHom (ZMod 2))
        ((D.numComponentsB - 1 + (Finset.univ.filter fun c => D.sign o c = 1).card : ℕ) :
          ZMod 2) := by
    refine Submodule.sum_mem _ fun s _ => ?_
    have hc := D.one_le_numCircles hk s
    have hpar := h.numCircles_parity o s
    refine hcongr (hmul (hpow _ hT1) (hpow _ hdelta)) ?_
    omega
  refine hcongr (hmul (hmul (hmul (hpow D.numCrossings hone) (hpow _ hT1)) (hpow _ hT2)) hsum) ?_
  omega

/-- **Vanishing coefficients of the Jones state sum.**  For a planar oriented code with `k ≥ 1`
components, the coefficient of `T ^ j` in the Laurent polynomial given by the Jones state sum is
zero whenever `j + k` is even: only the powers of `t ^ (1 / 2)` with the parity of `k - 1` occur.
The sum is written out. -/
theorem jonesSum_coeff_eq_zero {D : PD} (h : D.IsPlanar) (hk : 0 < D.numComponentsB)
    (o : D.Orientation) (j : ℤ) (hj : Even (j + D.numComponentsB)) :
    ((-1) ^ D.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^
              (D.numCircles s - 1)).coeff j = 0 := by
  by_contra hne
  have hmem := jonesSum_mem_gradeBy h hk o j (Finsupp.mem_support_iff.mpr hne)
  have hcast : ((j : ℤ) : ZMod 2) = (((D.numComponentsB - 1 : ℕ) : ℤ) : ZMod 2) := by
    rw [Int.cast_natCast]
    exact hmem
  rw [ZMod.intCast_eq_intCast_iff'] at hcast
  rw [Int.even_iff] at hj
  push_cast [Nat.cast_sub hk] at hcast
  omega

/-- **The Jones state sum of a knot diagram has no odd powers of `t ^ (1 / 2)`.**  For a planar
oriented code with one component, the coefficient of `T ^ j` in the Laurent polynomial given by
the Jones state sum is zero for every odd `j`.  The sum is written out. -/
theorem jonesSum_coeff_eq_zero_of_odd {D : PD} (h : D.IsPlanar) (hk : D.numComponentsB = 1)
    (o : D.Orientation) (j : ℤ) (hj : Odd j) :
    ((-1) ^ D.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^
              (D.numCircles s - 1)).coeff j = 0 := by
  refine jonesSum_coeff_eq_zero h (by omega) o j ?_
  rw [hk]
  exact hj.add_one

/-- The integer powers of the unit `T ^ n` of the ring of Laurent polynomials. -/
theorem val_unit_T_zpow (n i : ℤ) :
    (((isUnit_T (R := ℤ) n).unit ^ i : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (n * i) := by
  have base : ∀ m : ℕ,
      (((isUnit_T (R := ℤ) n).unit ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (n * m) := by
    intro m
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_comm]
  rcases Int.eq_nat_or_neg i with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, base]
  · rw [zpow_neg, zpow_natCast, Units.inv_eq_of_mul_eq_one_right]
    rw [base, ← T_add, mul_neg, add_neg_cancel]
    exact T_zero

/-- A Laurent polynomial with integer coefficients without odd powers of the variable is
obtained from a Laurent polynomial by substituting `T ^ 2` for the variable. -/
theorem exists_eval₂_unit_T_two_eq (P : ℤ[T;T⁻¹]) (hP : ∀ j : ℤ, Odd j → P.coeff j = 0) :
    ∃ W : ℤ[T;T⁻¹], eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T 2).unit W = P := by
  refine ⟨P.coeff.sum fun j r => C r * T (j / 2), ?_⟩
  rw [map_finsuppSum]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
  refine Finsupp.sum_congr fun j hj => ?_
  have hj' : P.coeff j ≠ 0 := Finsupp.mem_support_iff.mp hj
  have hev : Even j := by
    by_contra hodd
    exact hj' (hP j (Int.not_even_iff_odd.mp hodd))
  rw [eval₂_C_mul_T, val_unit_T_zpow, Int.two_mul_ediv_two_of_even hev, eq_intCast,
    ← eq_intCast (C : ℤ →+* ℤ[T;T⁻¹]), ← single_eq_C_mul_T]

/-- **The Jones state sum of a knot diagram is a Laurent polynomial in `t`.**  For a planar
oriented code with one component, the Laurent polynomial in `T = t ^ (1 / 2)` given by the Jones
state sum is obtained from a Laurent polynomial `W` with integer coefficients by substituting
`T ^ 2` for the variable.  The sum is written out. -/
theorem exists_eval₂_eq_jonesSum {D : PD} (h : D.IsPlanar) (hk : D.numComponentsB = 1)
    (o : D.Orientation) :
    ∃ W : ℤ[T;T⁻¹], eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T 2).unit W =
      (-1) ^ D.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^
              (D.numCircles s - 1) :=
  exists_eval₂_unit_T_two_eq _ fun j hj => jonesSum_coeff_eq_zero_of_odd h hk o j hj

end LinkPoly
