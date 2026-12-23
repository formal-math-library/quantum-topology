import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.Int.Even
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Int.Basic

/-!
# Units, values and unique factorisation in Laurent polynomial rings

Over a nontrivial (semi)ring without zero divisors the units of `R[T;T⁻¹]` are the monomials
`a T ^ n` with `a` a unit of `R`; over `ℤ` they are the signed powers `± T ^ n`. This is what
makes an Alexander polynomial, which is defined up to units, determined up to sign and a power
of the variable. The values at `T = 1` and `T = -1` are what the usual normalisations of such a
polynomial refer to.

The ring `R[T;T⁻¹]` is the localisation of the polynomial ring `R[X]` at the powers of `X`. A
localisation of a unique factorisation domain is a unique factorisation domain, so Laurent
polynomials over a unique factorisation domain factor uniquely, and any two of them have a
greatest common divisor. In particular this holds for the ring `ℤ[T;T⁻¹]` in which Alexander
polynomials live.

## Main results

* `LaurentPolynomial.exists_C_mul_T_of_mul_eq_oneB`: two factors of `1` are monomials.
* `LaurentPolynomial.isUnit_iff_exists_C_mul_T`: the units are the monomials with unit
  coefficient.
* `LaurentPolynomial.int_isUnit_iff`: the units of `ℤ[T;T⁻¹]` are `± T ^ n`.
* `LaurentPolynomial.eval₂_one_eq_sum`: the value at `T = 1` is the sum of the coefficients.
* `LaurentPolynomial.even_eval₂_neg_one_sub_eval₂_one`: the values of an integral Laurent
  polynomial at `T = -1` and `T = 1` have the same parity.
* `LaurentPolynomial.eval₂_invert`: the value of `f (T⁻¹)` at `x` is the value of `f` at `x⁻¹`.
* `LaurentPolynomial.uniqueFactorizationMonoid`: `R[T;T⁻¹]` is a unique factorisation monoid when
  `R` is.
* `LaurentPolynomial.nonempty_gcdMonoid_int`: the ring `ℤ[T;T⁻¹]` admits a structure of greatest
  common divisors.
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- Over a nontrivial semiring the powers of the variable are pairwise different. -/
theorem T_injective [Nontrivial R] : Function.Injective (T : ℤ → R[T;T⁻¹]) := by
  intro n m h
  by_contra hnm
  have h1 : (T n : R[T;T⁻¹]).coeff n = 1 := by
    rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have h2 : (T m : R[T;T⁻¹]).coeff n = 0 := by
    rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (fun h' => hnm h'.symm)]
  rw [h, h2] at h1
  exact zero_ne_one h1

/-- In the Laurent polynomial ring over a nontrivial semiring without zero divisors, two
factors of `1` are monomials `a T ^ n` and `b T ^ (-n)` with `a * b = 1`. -/
theorem exists_C_mul_T_of_mul_eq_oneB [NoZeroDivisors R] [Nontrivial R] {f g : R[T;T⁻¹]}
    (h : f * g = 1) :
    ∃ (n : ℤ) (a b : R), f = C a * T n ∧ g = C b * T (-n) ∧ a * b = 1 := by
  classical
  have hf : f ≠ 0 := by rintro rfl; simp at h
  have hg : g ≠ 0 := by rintro rfl; simp at h
  have hfs : f.coeff.support.Nonempty := by
    rwa [Finsupp.support_nonempty_iff, Ne, AddMonoidAlgebra.coeff_eq_zero]
  have hgs : g.coeff.support.Nonempty := by
    rwa [Finsupp.support_nonempty_iff, Ne, AddMonoidAlgebra.coeff_eq_zero]
  set a := f.coeff.support.max' hfs with ha
  set a' := f.coeff.support.min' hfs with ha'
  set b := g.coeff.support.max' hgs with hb
  set b' := g.coeff.support.min' hgs with hb'
  have hamem : a ∈ f.coeff.support := Finset.max'_mem _ _
  have ha'mem : a' ∈ f.coeff.support := Finset.min'_mem _ _
  have hbmem : b ∈ g.coeff.support := Finset.max'_mem _ _
  have hb'mem : b' ∈ g.coeff.support := Finset.min'_mem _ _
  have hmax : UniqueAdd f.coeff.support g.coeff.support a b := by
    intro x y hx hy hxy
    have h1 : x ≤ a := Finset.le_max' _ _ hx
    have h2 : y ≤ b := Finset.le_max' _ _ hy
    constructor <;> omega
  have hmin : UniqueAdd f.coeff.support g.coeff.support a' b' := by
    intro x y hx hy hxy
    have h1 : a' ≤ x := Finset.min'_le _ _ hx
    have h2 : b' ≤ y := Finset.min'_le _ _ hy
    constructor <;> omega
  have h1 := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hmax
  have h2 := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hmin
  rw [h] at h1 h2
  have hne1 : f.coeff a * g.coeff b ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.mp hamem) (Finsupp.mem_support_iff.mp hbmem)
  have hne2 : f.coeff a' * g.coeff b' ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.mp ha'mem) (Finsupp.mem_support_iff.mp hb'mem)
  have hone : ∀ n : ℤ, (1 : R[T;T⁻¹]).coeff n ≠ 0 → n = 0 := by
    intro n hn
    by_contra hn0
    apply hn
    rw [← single_zero_one_eq_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    exact fun h => hn0 h.symm
  have e1 : a + b = 0 := hone _ (h1 ▸ hne1)
  have e2 : a' + b' = 0 := hone _ (h2 ▸ hne2)
  have le1 : a' ≤ a := Finset.min'_le _ _ hamem
  have le2 : b' ≤ b := Finset.min'_le _ _ hbmem
  have hfsingle : f = C (f.coeff a) * T a := by
    rw [← single_eq_C_mul_T]
    ext n
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hn
    · rw [hn]
    · by_contra hne
      have hmem : n ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
      have := Finset.le_max' _ _ hmem
      have := Finset.min'_le _ _ hmem
      omega
  have hgsingle : g = C (g.coeff b) * T b := by
    rw [← single_eq_C_mul_T]
    ext n
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hn
    · rw [hn]
    · by_contra hne
      have hmem : n ∈ g.coeff.support := Finsupp.mem_support_iff.mpr hne
      have := Finset.le_max' _ _ hmem
      have := Finset.min'_le _ _ hmem
      omega
  refine ⟨a, f.coeff a, g.coeff b, hfsingle, ?_, ?_⟩
  · have hba : b = -a := by omega
    rw [← hba]; exact hgsingle
  · rw [← h1, e1, ← single_zero_one_eq_one, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- The units of a Laurent polynomial ring over a nontrivial semiring without zero divisors are
the monomials `a T ^ n` with `a` a unit of the coefficients. -/
theorem isUnit_iff_exists_C_mul_T [NoZeroDivisors R] [Nontrivial R] {f : R[T;T⁻¹]} :
    IsUnit f ↔ ∃ (n : ℤ) (a : R), IsUnit a ∧ f = C a * T n := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨n, a, b, h1, h2, hab⟩ := exists_C_mul_T_of_mul_eq_oneB u.mul_inv
    obtain ⟨m, b', a', h3, h4, hba⟩ := exists_C_mul_T_of_mul_eq_oneB u.inv_mul
    have hnm : m = -n := by
      have h5 : (C b * T (-n) : R[T;T⁻¹]) = C b' * T m := h2.symm.trans h3
      have hb0 : b ≠ 0 := by rintro rfl; simp at hab
      have h6 := congrArg (fun p : R[T;T⁻¹] => p.coeff (-n)) h5
      simp only [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
        Finsupp.single_apply] at h6
      by_contra hne
      rw [if_neg hne] at h6
      exact hb0 h6
    subst hnm
    have hbb : b = b' := by
      have h5 : (C b * T (-n) : R[T;T⁻¹]) = C b' * T (-n) := h2.symm.trans h3
      have h6 := congrArg (fun p : R[T;T⁻¹] => p.coeff (-n)) h5
      simpa only [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        using h6
    subst hbb
    have haa : a = a' := by
      have h5 : (C a * T n : R[T;T⁻¹]) = C a' * T (- -n) := h1.symm.trans h4
      rw [neg_neg] at h5
      have h6 := congrArg (fun p : R[T;T⁻¹] => p.coeff n) h5
      simpa only [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        using h6
    subst haa
    exact ⟨n, a, ⟨⟨a, b, hab, hba⟩, rfl⟩, h1⟩
  · rintro ⟨n, a, ha, rfl⟩
    exact (ha.map C).mul (isUnit_T n)

end Semiring

/-- The units of `ℤ[T;T⁻¹]` are the signed powers `± T ^ n` of the variable. -/
theorem int_isUnit_iff {f : ℤ[T;T⁻¹]} : IsUnit f ↔ ∃ n : ℤ, f = T n ∨ f = -T n := by
  rw [isUnit_iff_exists_C_mul_T]
  constructor
  · rintro ⟨n, a, ha, rfl⟩
    rcases Int.isUnit_iff.mp ha with rfl | rfl
    · exact ⟨n, Or.inl (by simp)⟩
    · exact ⟨n, Or.inr (by simp)⟩
  · rintro ⟨n, rfl | rfl⟩
    · exact ⟨n, 1, isUnit_one, by simp⟩
    · exact ⟨n, -1, isUnit_one.neg, by simp⟩

/-! ### Values at `1` and `-1` -/

/-- The value at `T = 1` of a Laurent polynomial is the sum of its coefficients. -/
theorem eval₂_one_eq_sum {R : Type*} [CommSemiring R] (f : R[T;T⁻¹]) :
    eval₂ (RingHom.id R) 1 f = f.coeff.sum fun _ a => a := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> simp
  | C_mul_T n a =>
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl,
      single_eq_C_mul_T]
    simp

/-- The values at `T = -1` and at `T = 1` of an integral Laurent polynomial have the same
parity. -/
theorem even_eval₂_neg_one_sub_eval₂_one (f : ℤ[T;T⁻¹]) :
    Even (eval₂ (RingHom.id ℤ) (-1) f - eval₂ (RingHom.id ℤ) 1 f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have h : eval₂ (RingHom.id ℤ) (-1) (p + q) - eval₂ (RingHom.id ℤ) 1 (p + q) =
        (eval₂ (RingHom.id ℤ) (-1) p - eval₂ (RingHom.id ℤ) 1 p) +
          (eval₂ (RingHom.id ℤ) (-1) q - eval₂ (RingHom.id ℤ) 1 q) := by
      simp only [map_add]; ring
    rw [h]
    exact hp.add hq
  | C_mul_T n a =>
    simp only [eval₂_C_mul_T, RingHom.id_apply, one_zpow, Units.val_one, mul_one]
    rcases Int.even_or_odd n with hn | hn
    · rw [hn.neg_one_zpow]; simp
    · rw [hn.neg_one_zpow]
      refine ⟨-a, ?_⟩
      simp only [Units.val_neg, Units.val_one]
      ring

/-- Evaluating `f (T⁻¹)` at a unit `x` is evaluating `f` at `x⁻¹`. -/
theorem eval₂_invert {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (x : Sˣ)
    (f : R[T;T⁻¹]) : eval₂ φ x (invert f) = eval₂ φ x⁻¹ f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    simp only [map_mul, invert_C, invert_T, eval₂_C, eval₂_T, inv_zpow', zpow_neg]

/-! ### Unique factorisation -/

/-- Laurent polynomials over a unique factorisation domain form a unique factorisation domain. -/
theorem uniqueFactorizationMonoid (R : Type*) [CommRing R] [UniqueFactorizationMonoid R] :
    UniqueFactorizationMonoid R[T;T⁻¹] :=
  UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial R))
    R[T;T⁻¹]

/-- The ring of integral Laurent polynomials admits a structure of greatest common divisors. -/
theorem nonempty_gcdMonoid_int : Nonempty (GCDMonoid ℤ[T;T⁻¹]) :=
  have := uniqueFactorizationMonoid ℤ
  ⟨(Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid ℤ[T;T⁻¹]))).toGCDMonoid⟩

end LaurentPolynomial
