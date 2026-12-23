/-
The breadth of a product of Laurent polynomials over a ring without zero divisors.
-/
import Canon.Algebra.LaurentBreadth
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The breadth of a product

Over a ring without zero divisors the breadth of Laurent polynomials is additive on products of
non-zero polynomials: the highest exponents add and so do the lowest ones.  Hence the units have
breadth `0`, and polynomials that differ by a unit have the same breadth.

* `LaurentPolynomial.breadth_mul`: `breadth (f * g) = breadth f + breadth g` for `f, g ≠ 0`.
* `LaurentPolynomial.breadth_pow_two`: the breadth of a square.
* `LaurentPolynomial.breadth_eq_zero_of_isUnit`: units have breadth `0`.
* `LaurentPolynomial.breadth_congr_of_associated`: associated polynomials have the same
  breadth.
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable {R : Type*} [Semiring R]

/-- If the coefficients of `f` at `r` and at `s` are not zero and every exponent of `f` lies
between `r` and `s`, the breadth of `f` is `s - r`. -/
theorem breadth_eq_of_extremes {f : R[T;T⁻¹]} {r s : ℤ} (hr : f.coeff r ≠ 0)
    (hs : f.coeff s ≠ 0) (h : ∀ n, f.coeff n ≠ 0 → r ≤ n ∧ n ≤ s) :
    breadth f = ((s - r).toNat : ℕ) := by
  have hne : f.coeff.support.Nonempty := ⟨r, Finsupp.mem_support_iff.mpr hr⟩
  have hmax : f.coeff.support.max' hne = s :=
    (Finset.max'_eq_iff _ _ _).mpr
      ⟨Finsupp.mem_support_iff.mpr hs, fun b hb => (h b (Finsupp.mem_support_iff.mp hb)).2⟩
  have hmin : f.coeff.support.min' hne = r :=
    (Finset.min'_eq_iff _ _ _).mpr
      ⟨Finsupp.mem_support_iff.mpr hr, fun b hb => (h b (Finsupp.mem_support_iff.mp hb)).1⟩
  rw [breadth, dif_pos hne, hmax, hmin]

/-- A non-zero Laurent polynomial has a lowest exponent `r` and a highest exponent `s`, and its
breadth is `s - r`. -/
theorem exists_extremes_breadth {f : R[T;T⁻¹]} (hf : f ≠ 0) :
    ∃ r s : ℤ, r ≤ s ∧ f.coeff r ≠ 0 ∧ f.coeff s ≠ 0 ∧ (∀ n, f.coeff n ≠ 0 → r ≤ n ∧ n ≤ s) ∧
      breadth f = ((s - r).toNat : ℕ) := by
  have hne : f.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    exact fun h => hf (AddMonoidAlgebra.coeff_injective (by simpa using h))
  have hr := Finsupp.mem_support_iff.mp (f.coeff.support.min'_mem hne)
  have hs := Finsupp.mem_support_iff.mp (f.coeff.support.max'_mem hne)
  have h : ∀ n, f.coeff n ≠ 0 → f.coeff.support.min' hne ≤ n ∧ n ≤ f.coeff.support.max' hne :=
    fun n hn => ⟨Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hn),
      Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hn)⟩
  exact ⟨_, _, (h _ hr).2, hr, hs, h, breadth_eq_of_extremes hr hs h⟩

/-- **The breadth is additive.**  Over a ring without zero divisors, the breadth of a product of
two non-zero Laurent polynomials is the sum of their breadths. -/
theorem breadth_mul [NoZeroDivisors R] {f g : R[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0) :
    breadth (f * g) = breadth f + breadth g := by
  classical
  obtain ⟨r, s, hrs, hr, hs, h, hb⟩ := exists_extremes_breadth hf
  obtain ⟨r', s', hrs', hr', hs', h', hb'⟩ := exists_extremes_breadth hg
  have htop : (f * g).coeff (s + s') = f.coeff s * g.coeff s' :=
    AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd fun a b ha hb hab => by
      have h1 := (h a (Finsupp.mem_support_iff.mp ha)).2
      have h2 := (h' b (Finsupp.mem_support_iff.mp hb)).2
      constructor <;> omega
  have hbot : (f * g).coeff (r + r') = f.coeff r * g.coeff r' :=
    AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd fun a b ha hb hab => by
      have h1 := (h a (Finsupp.mem_support_iff.mp ha)).1
      have h2 := (h' b (Finsupp.mem_support_iff.mp hb)).1
      constructor <;> omega
  have hall : ∀ n, (f * g).coeff n ≠ 0 → r + r' ≤ n ∧ n ≤ s + s' := by
    intro n hn
    by_contra hcon
    refine hn ?_
    rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => if_neg fun hab => hcon ?_
    have h1 := h a (Finsupp.mem_support_iff.mp ha)
    have h2 := h' b (Finsupp.mem_support_iff.mp hb)
    constructor <;> omega
  rw [breadth_eq_of_extremes (f := f * g) (by rw [hbot]; exact mul_ne_zero hr hr')
    (by rw [htop]; exact mul_ne_zero hs hs') hall, hb, hb', ← Nat.cast_add]
  congr 1
  omega

/-- Over a ring without zero divisors, the breadth of the square of a non-zero Laurent
polynomial is twice its breadth. -/
theorem breadth_pow_two [NoZeroDivisors R] {f : R[T;T⁻¹]} (hf : f ≠ 0) :
    breadth (f ^ 2) = breadth f + breadth f := by
  rw [pow_two, breadth_mul hf hf]

/-- The constant polynomial `1` has breadth `0`. -/
theorem breadth_one [Nontrivial R] : breadth (1 : R[T;T⁻¹]) = 0 := by
  have h1 : (1 : R[T;T⁻¹]).coeff 0 ≠ 0 := by
    rw [← T_zero, T_apply, if_pos rfl]
    exact one_ne_zero
  have h := breadth_eq_of_extremes (f := (1 : R[T;T⁻¹])) (r := 0) (s := 0) h1 h1 fun n hn => by
    by_contra hcon
    refine hn ?_
    have hn0 : (0 : ℤ) ≠ n := fun h0 => hcon (by omega)
    rw [← T_zero, T_apply, if_neg hn0]
  simpa using h

end LaurentPolynomial

namespace LaurentPolynomial

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over a domain, the units of the ring of Laurent polynomials have breadth `0`. -/
theorem breadth_eq_zero_of_isUnit {u : R[T;T⁻¹]} (hu : IsUnit u) : breadth u = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := hu.ne_zero
  have hv0 : v ≠ 0 := fun h => by
    rw [h, mul_zero] at hv
    exact zero_ne_one hv
  have h := breadth_mul hu0 hv0
  rw [hv, breadth_one] at h
  obtain ⟨a, ha⟩ : ∃ a : ℕ, breadth u = a := by
    obtain ⟨r, s, -, -, -, -, hb⟩ := exists_extremes_breadth hu0
    exact ⟨_, hb⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, breadth v = b := by
    obtain ⟨r, s, -, -, -, -, hb⟩ := exists_extremes_breadth hv0
    exact ⟨_, hb⟩
  rw [ha, hb] at h
  have h2 : 0 = a + b := by exact_mod_cast h
  rw [ha]
  have h3 : a = 0 := by omega
  rw [h3]
  rfl

/-- Over a domain, Laurent polynomials that differ by a unit have the same breadth. -/
theorem breadth_congr_of_associated {f g : R[T;T⁻¹]} (h : Associated f g) :
    breadth f = breadth g := by
  obtain ⟨u, rfl⟩ := h
  by_cases hf : f = 0
  · rw [hf, zero_mul]
  · rw [breadth_mul hf u.isUnit.ne_zero, breadth_eq_zero_of_isUnit u.isUnit, add_zero]

end LaurentPolynomial
