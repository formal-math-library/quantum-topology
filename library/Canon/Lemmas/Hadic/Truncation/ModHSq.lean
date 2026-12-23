/-
Elements of an algebra over `k⟦X⟧` modulo `h²`.
-/
import Canon.Lemmas.Hadic.Truncation.ModH
import Canon.Lemmas.Hadic.ExpSeries

/-!
# Computations modulo `h²`

The reduction `Hadic.Truncation.mk k A 2 : A → A / h² A` kills the multiples of `h²` and the
products of two multiples of `h`.  The exponential and the `q`-exponential of a multiple `x` of
`h` are `1 + x` modulo `h²`.

## Main results

* `Hadic.mk_two_X_sq_smul`, `Hadic.mk_two_mul_eq_zero`: the class of `h² • y` and the product
  of the classes of two multiples of `h` vanish.
* `Hadic.exists_eq_add_X_sq_smul_of_mk_two`: two elements of the same class differ by a multiple
  of `h²`.
* `Hadic.mk_two_mul`: the product of `1 + x` and `1 + x'` is `1 + (x + x')`, for multiples of `h`.
* `Hadic.mk_two_map`: an algebra map preserves equality of classes.
* `Hadic.mk_two_smul`: the class of `c • z` is that of `h • c₁ • z`, for a series `c` without
  constant term and with linear coefficient `c₁`.
* `Hadic.exists_map_mul_eq_of_mk_two`: if `a` is `1 + h • y` modulo `h²`, then `φ a * a` is
  `1 + h • (φ y + y)` modulo `h²`, for every endomorphism `φ` of the algebra.
* `Hadic.mk_two_exp`, `Hadic.mk_two_qExp`: the exponential and the `q`-exponential of a
  multiple `x` of `h` have the class `1 + x`; `Hadic.mk_two_exp_mul_qExp`: the class of the
  product of an exponential and a `q`-exponential.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- A multiple of `h²` is `0` modulo `h²`. -/
theorem mk_two_X_sq_smul (y : A) : Truncation.mk k A 2 ((X : k⟦X⟧) ^ 2 • y) = 0 := by
  rw [map_smul]
  exact Truncation.pow_smul k A 2 _

/-- The product of two multiples of `h` is `0` modulo `h²`. -/
theorem mk_two_mul_eq_zero {x x' : A} (hx : ∃ y : A, x = (X : k⟦X⟧) • y)
    (hx' : ∃ y : A, x' = (X : k⟦X⟧) • y) :
    Truncation.mk k A 2 x * Truncation.mk k A 2 x' = 0 := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨y', rfl⟩ := hx'
  rw [← map_mul, smul_mul_smul_comm, ← pow_two, mk_two_X_sq_smul]

/-- Two elements with the same class modulo `h²` differ by a multiple of `h²`. -/
theorem exists_eq_add_X_sq_smul_of_mk_two {a b : A}
    (h : Truncation.mk k A 2 a = Truncation.mk k A 2 b) :
    ∃ y : A, a = b + (X : k⟦X⟧) ^ 2 • y := by
  have h0 : Truncation.mk k A 2 (a - b) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨y, hy⟩ := (Truncation.mk_eq_zero_iff k).mp h0
  exact ⟨y, by rw [hy]; abel⟩

/-- Modulo `h²`, the product of `1 + x` and `1 + x'` is `1 + (x + x')`, for multiples `x`, `x'`
of `h`. -/
theorem mk_two_mul {a b x x' : A} (ha : Truncation.mk k A 2 a = 1 + Truncation.mk k A 2 x)
    (hb : Truncation.mk k A 2 b = 1 + Truncation.mk k A 2 x')
    (hx : ∃ y : A, x = (X : k⟦X⟧) • y) (hx' : ∃ y : A, x' = (X : k⟦X⟧) • y) :
    Truncation.mk k A 2 (a * b) = 1 + Truncation.mk k A 2 (x + x') := by
  rw [map_mul, ha, hb, add_mul, one_mul, mul_add, mul_one, mk_two_mul_eq_zero k hx hx', add_zero,
    map_add]
  abel

/-- An algebra map preserves equality modulo `h²`. -/
theorem mk_two_map {B : Type*} [Ring B] [Algebra k⟦X⟧ B] (φ : A →ₐ[k⟦X⟧] B) {a a' : A}
    (h : Truncation.mk k A 2 a = Truncation.mk k A 2 a') :
    Truncation.mk k B 2 (φ a) = Truncation.mk k B 2 (φ a') := by
  obtain ⟨y, rfl⟩ := exists_eq_add_X_sq_smul_of_mk_two k h
  rw [map_add, map_smul, map_add, mk_two_X_sq_smul, add_zero]

/-- Modulo `h²`, the multiple `c • z` by a series `c` without constant term is `h • c₁ • z`, for
the linear coefficient `c₁` of `c`. -/
theorem mk_two_smul {c : k⟦X⟧} (hc : constantCoeff c = 0) (z : A) :
    Truncation.mk k A 2 (c • z) =
      Truncation.mk k A 2 ((X : k⟦X⟧) • (PowerSeries.C (coeff 1 c) : k⟦X⟧) • z) := by
  have hdvd : (X : k⟦X⟧) ^ 2 ∣ c - X * PowerSeries.C (coeff 1 c) := by
    rw [X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · simp [hc]
    · rw [map_sub, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]
      simp
  obtain ⟨c₂, h2⟩ := hdvd
  have e : c = X * PowerSeries.C (coeff 1 c) + X ^ 2 * c₂ := by rw [← h2]; ring
  conv_lhs => rw [e]
  rw [add_smul, mul_smul, mul_smul, map_add, mk_two_X_sq_smul, add_zero]

/-- If `a` is `1 + h • y` modulo `h²`, then `φ a * a` is `1 + h • (φ y + y)` modulo `h²`, for
every endomorphism `φ` of the algebra. -/
theorem exists_map_mul_eq_of_mk_two (φ : A →ₐ[k⟦X⟧] A) {a y : A}
    (h : Truncation.mk k A 2 a = 1 + Truncation.mk k A 2 ((X : k⟦X⟧) • y)) :
    ∃ Y : A, φ a * a = 1 + (X : k⟦X⟧) • (φ y + y) + (X : k⟦X⟧) ^ 2 • Y := by
  have h' : Truncation.mk k A 2 a = Truncation.mk k A 2 (1 + (X : k⟦X⟧) • y) := by
    rw [h, map_add, map_one]
  have hφ : Truncation.mk k A 2 (φ a) = 1 + Truncation.mk k A 2 ((X : k⟦X⟧) • φ y) := by
    rw [mk_two_map k φ h', map_add, map_one, map_smul, map_add, map_one]
  refine exists_eq_add_X_sq_smul_of_mk_two k ?_
  rw [mk_two_mul k hφ h ⟨_, rfl⟩ ⟨_, rfl⟩, ← smul_add, map_add (Truncation.mk k A 2) 1, map_one]

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The `q`-exponential of a multiple `x` of `h` is `1 + x` modulo `h²`, at every base. -/
theorem mk_two_qExp (p : k⟦X⟧) {x : A} (hx : ∃ y : A, x = (X : k⟦X⟧) • y) :
    Truncation.mk k A 2 (qExp k p x) = 1 + Truncation.mk k A 2 x :=
  map_qExp_of_sq_eq_zero k (Truncation.mk k A 2) p hx
    (by rw [pow_two, mk_two_mul_eq_zero k hx hx])

/-- The exponential of a multiple `x` of `h` is `1 + x` modulo `h²`. -/
theorem mk_two_exp [Algebra ℚ k] {x : A} (hx : ∃ y : A, x = (X : k⟦X⟧) • y) :
    Truncation.mk k A 2 (exp k x) = 1 + Truncation.mk k A 2 x := by
  have hsq : Truncation.mk k A 2 x ^ 2 = 0 := by rw [pow_two, mk_two_mul_eq_zero k hx hx]
  rw [map_exp k (Truncation.mk k A 2) hx, exp,
    tsum_eq_sum_range k 2 fun m hm => by
      rw [← Nat.sub_add_cancel hm, pow_add, hsq, mul_zero, smul_zero]]
  simp [Finset.sum_range_succ]

/-- Modulo `h²`, the product of the exponential of `c • z` and the `q`-exponential of `c' • z'`
is `1 + h • (a • z + b • z')`, for series `c`, `c'` without constant term and with linear
coefficients `a`, `b`. -/
theorem mk_two_exp_mul_qExp [Algebra ℚ k] (p : k⟦X⟧) {c c' : k⟦X⟧} {a b : k}
    (hc : constantCoeff c = 0) (hc' : constantCoeff c' = 0) (ha : coeff 1 c = a)
    (hb : coeff 1 c' = b) (z z' : A) :
    Truncation.mk k A 2 (exp k (c • z) * qExp k p (c' • z')) =
      1 + Truncation.mk k A 2 ((X : k⟦X⟧) •
        ((PowerSeries.C a : k⟦X⟧) • z + (PowerSeries.C b : k⟦X⟧) • z')) := by
  have hx : ∃ y : A, c • z = (X : k⟦X⟧) • y := by
    obtain ⟨c₀, rfl⟩ := X_dvd_iff.mpr hc
    exact ⟨c₀ • z, mul_smul _ _ _⟩
  have hx' : ∃ y : A, c' • z' = (X : k⟦X⟧) • y := by
    obtain ⟨c₀, rfl⟩ := X_dvd_iff.mpr hc'
    exact ⟨c₀ • z', mul_smul _ _ _⟩
  rw [mk_two_mul k (mk_two_exp k hx) (mk_two_qExp k p hx') hx hx', map_add, mk_two_smul k hc,
    mk_two_smul k hc', ← map_add, ← smul_add, ha, hb]

end Hadic
