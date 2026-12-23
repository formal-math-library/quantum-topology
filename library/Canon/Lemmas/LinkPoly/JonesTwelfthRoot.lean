/-
The Jones polynomial at a primitive twelfth root of unity, from its modulus.
-/
import Canon.LinkPoly.Jones
import Canon.Lemmas.LinkPoly.JonesParity
import Canon.Lemmas.LinkPoly.JonesCubeRoot
import Canon.Lemmas.Khovanov.JonesStateSum
import Canon.Lemmas.LaurentPolynomial.FiniteRange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Jones polynomial at `t = exp (π i / 3)` from its modulus

At `t ^ (1 / 2) = exp (π i / 6) = u * ζ`, with `ζ` a primitive cube root of unity and
`u ^ 2 = -1`, the Jones polynomial `V` of a planar diagram with `k ≥ 1` components is
`u ^ (k - 1)` times an element of the lattice spanned by `1` and `ζ` that is congruent modulo
`2` to the value `1` of `V` at `ζ`: the exponents of `V` have the parity of `k - 1`.  An element
`A + B ζ` of this lattice with `A` odd, `B` even and norm `3 ^ d` is `± (1 + 2 ζ) ^ d`, and
`1 + 2 ζ = i √3`.  Hence the modulus of the value determines the value up to sign:

* `LinkPoly.exists_eval₂_jones_exp_eq_of_normSq`: if `|V|² = 3 ^ d` then
  `V = ± i ^ (k - 1) * (i √3) ^ d`.
-/

open LaurentPolynomial

namespace LinkPoly

/-! ### The lattice spanned by `1` and a primitive cube root of unity -/

section lattice

variable {S : Type*} [CommRing S]

/-- The powers of a primitive cube root of unity `ζ` are integer combinations of `1` and `ζ`. -/
theorem exists_zpow_eq_add_mul (ζ : Sˣ) (hζ : (ζ : S) ^ 2 + ζ + 1 = 0) (j : ℤ) :
    ∃ a b : ℤ, ((ζ ^ j : Sˣ) : S) = a + b * ζ := by
  have hinv : ((ζ⁻¹ : Sˣ) : S) = -1 - ζ := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    linear_combination -hζ
  induction j using Int.induction_on with
  | zero => exact ⟨1, 0, by simp⟩
  | succ i ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨-b, a - b, ?_⟩
    rw [zpow_add_one, Units.val_mul, h]
    push_cast
    linear_combination (b : S) * hζ
  | pred i ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨b - a, -a, ?_⟩
    rw [zpow_sub_one, Units.val_mul, h, hinv]
    push_cast
    linear_combination (-(b : S)) * hζ

/-- Let `ζ` be a primitive cube root of unity and `u` a square root of `-1`.  If a Laurent
polynomial with integer coefficients has only exponents of the parity of `k - 1`, its value at
`u * ζ` is `u ^ (k - 1)` times an element that is congruent modulo `2` to its value at `ζ`, in
the lattice spanned by `1` and `ζ`. -/
theorem exists_eval₂_mul_eq (ζ u : Sˣ) (hζ : (ζ : S) ^ 2 + ζ + 1 = 0) (hu : (u : S) ^ 2 = -1)
    (p : ℤ[T;T⁻¹]) {k : ℕ} (hk : 0 < k) (hp : ∀ j : ℤ, Even (j + k) → p.coeff j = 0) :
    ∃ a b : ℤ, eval₂ (Int.castRingHom S) (u * ζ) p =
      (u : S) ^ (k - 1) * (eval₂ (Int.castRingHom S) ζ p + 2 * (a + b * ζ)) := by
  have hu' : u ^ 2 = -1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hu]; simp)
  -- the pointwise statement
  have hpt : ∀ j ∈ p.coeff.support, ∃ a b : ℤ, (((u * ζ) ^ j : Sˣ) : S) =
      (u : S) ^ (k - 1) * (((ζ ^ j : Sˣ) : S) + 2 * (a + b * ζ)) := by
    intro j hj
    have hodd : ¬ Even (j + k) := fun h => (Finsupp.mem_support_iff.mp hj) (hp j h)
    obtain ⟨m, hm⟩ : ∃ m : ℤ, j = ((k - 1 : ℕ) : ℤ) + 2 * m := by
      rw [Int.not_even_iff_odd] at hodd
      obtain ⟨r, hr⟩ := hodd
      exact ⟨r - (k - 1 : ℕ), by push_cast [Nat.cast_sub hk]; omega⟩
    have e1 : (u * ζ) ^ j = u ^ (k - 1) * (-1) ^ m * ζ ^ j := by
      rw [mul_zpow]
      congr 1
      rw [hm, zpow_add, zpow_natCast, zpow_mul, zpow_ofNat, hu']
    rcases Int.even_or_odd m with hm2 | hm2
    · refine ⟨0, 0, ?_⟩
      rw [e1, hm2.neg_one_zpow]
      simp
    · obtain ⟨a, b, hab⟩ := exists_zpow_eq_add_mul ζ hζ j
      refine ⟨-a, -b, ?_⟩
      rw [e1, hm2.neg_one_zpow]
      simp only [mul_neg, mul_one, Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val, neg_mul]
      rw [hab]
      push_cast
      ring
  rw [eval₂_eq_sum, eval₂_eq_sum]
  generalize p.coeff.support = s at hpt
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | insert j s hjs ih =>
    obtain ⟨a₁, b₁, h₁⟩ := hpt j (Finset.mem_insert_self j s)
    obtain ⟨a₂, b₂, h₂⟩ := ih fun i hi => hpt i (Finset.mem_insert_of_mem hi)
    refine ⟨p.coeff j * a₁ + a₂, p.coeff j * b₁ + b₂, ?_⟩
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs, h₁, h₂]
    simp only [eq_intCast]
    push_cast
    ring

/-- Descent in the lattice spanned by `1` and a primitive cube root of unity `ζ`: an element
`A + B ζ` with `A` odd, `B` even and norm `A ^ 2 - A B + B ^ 2 = 3 ^ d` is `± (1 + 2 ζ) ^ d`. -/
theorem exists_add_mul_eq_pow (ζ : S) (hζ : ζ ^ 2 + ζ + 1 = 0) (d : ℕ) (A B : ℤ) (hA : Odd A)
    (hB : Even B) (h : A ^ 2 - A * B + B ^ 2 = 3 ^ d) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (A : S) + B * ζ = ε * (1 + 2 * ζ) ^ d := by
  induction d generalizing A B with
  | zero =>
    rw [pow_zero] at h
    have hB2 : B ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * A - B)]
    have hB0 : B = 0 := by
      obtain ⟨r, hr⟩ := hB
      have : -1 ≤ B ∧ B ≤ 1 := by constructor <;> nlinarith
      omega
    subst hB0
    have hA1 : A = 1 ∨ A = -1 := by
      have : (A - 1) * (A + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · left; omega
      · right; omega
    rcases hA1 with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩
  | succ d ih =>
    have h3 : (3 : ℤ) ∣ (A + B) ^ 2 := ⟨3 ^ d + A * B, by rw [pow_succ] at h; linear_combination h⟩
    obtain ⟨c, hc⟩ := Int.prime_three.dvd_of_dvd_pow h3
    have hnorm : (B - c) ^ 2 - (B - c) * (B - 2 * c) + (B - 2 * c) ^ 2 = 3 ^ d := by
      have hA' : A = 3 * c - B := by linear_combination hc
      subst hA'
      have : 3 * ((B - c) ^ 2 - (B - c) * (B - 2 * c) + (B - 2 * c) ^ 2) = 3 * 3 ^ d := by
        rw [pow_succ] at h
        linear_combination h
      exact mul_left_cancel₀ (by norm_num) this
    have hodd : Odd (B - c) := by
      obtain ⟨r, hr⟩ := hB
      obtain ⟨t, ht⟩ := hA
      exact ⟨c - t - 1, by omega⟩
    have heven : Even (B - 2 * c) := by
      obtain ⟨r, hr⟩ := hB
      exact ⟨r - c, by omega⟩
    obtain ⟨ε, hε, he⟩ := ih (B - c) (B - 2 * c) hodd heven hnorm
    refine ⟨ε, hε, ?_⟩
    rw [pow_succ, ← mul_assoc, ← he]
    have hA' : (A : S) = 3 * c - B := by
      have : A = 3 * c - B := by linear_combination hc
      rw [this]; push_cast; ring
    rw [hA']
    push_cast
    linear_combination (-2 * ((B : S) - 2 * c)) * hζ

end lattice

/-! ### The value at `t ^ (1 / 2) = exp (π i / 6)` -/

open Diagram in
/-- **The Jones polynomial at `t = exp (π i / 3)` from its modulus.**  Let `D` be a planar
oriented diagram with `k ≥ 1` components and `V` its Jones polynomial.  If the value of `V` at
`t ^ (1 / 2) = exp (π i / 6)` has squared modulus `3 ^ d`, then it is
`ε * i ^ (k - 1) * (i * √3) ^ d` for a sign `ε = ± 1`. -/
theorem exists_eval₂_jones_exp_eq_of_normSq {D : PD} (hD : D.IsPlanar)
    (hk : 0 < D.numComponentsB) (o : D.Orientation) (d : ℕ)
    (h : Complex.normSq (eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _))
        (jones D o)) = 3 ^ d) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _)) (jones D o) =
        ε * Complex.I ^ (D.numComponentsB - 1) * (Complex.I * (Real.sqrt 3 : ℂ)) ^ d := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  -- the primitive cube root of unity `ζ = exp (2 π i / 3)` and the fourth root `u = -i`
  have hζ0 : (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) ^ 2 +
      (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) + 1 = 0 := by
    linear_combination ((Real.sqrt 3 : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4 : ℂ) * h3
  have hζne : (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) ≠ 0 := by
    intro h0
    rw [h0] at hζ0
    norm_num at hζ0
  set ζ : ℂˣ := Units.mk0 _ hζne with hζdef
  set u : ℂˣ := Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero) with hudef
  have hζ : (ζ : ℂ) ^ 2 + ζ + 1 = 0 := hζ0
  have hu : (u : ℂ) ^ 2 = -1 := by
    rw [hudef, Units.val_mk0, neg_sq, Complex.I_sq]
  have hexp : Complex.exp (Real.pi * Complex.I / 6) =
      (Real.sqrt 3 : ℂ) / 2 + 1 / 2 * Complex.I := by
    have e : (Real.pi * Complex.I / 6 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_six,
      Real.sin_pi_div_six]
    push_cast
    ring
  have hx : (Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _) : ℂˣ) =
      u * ζ := by
    ext
    rw [Units.val_mul, hζdef, hudef, Units.val_mk0, Units.val_mk0, Units.val_mk0, hexp]
    linear_combination ((Real.sqrt 3 : ℂ) / 2) * Complex.I_sq
  have h1 : eval₂ (Int.castRingHom ℂ) ζ (jones D o) = 1 := by
    rw [eval₂_jones]
    exact jonesAt_eq_one_of_cube_root ζ hζ D o
  obtain ⟨a, b, hab⟩ := exists_eval₂_mul_eq ζ u hζ hu (jones D o) hk
    fun j hj => jonesSum_coeff_eq_zero hD hk o j hj
  rw [h1] at hab
  rw [hx] at h ⊢
  rw [hab] at h ⊢
  -- the norm
  have hnu : Complex.normSq ((u : ℂ) ^ (D.numComponentsB - 1)) = 1 := by
    rw [map_pow, hudef, Units.val_mk0, Complex.normSq_neg, Complex.normSq_I, one_pow]
  have hform : (1 + 2 * ((a : ℂ) + b * ζ) : ℂ) =
      ((1 + 2 * a - b : ℝ) : ℂ) + ((b * Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
    rw [hζdef, Units.val_mk0]
    push_cast
    ring
  have hZ : (1 + 2 * a) ^ 2 - (1 + 2 * a) * (2 * b) + (2 * b) ^ 2 = (3 : ℤ) ^ d := by
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [map_mul, hnu, one_mul, hform, Complex.normSq_add_mul_I, mul_pow, hs] at h
    have : (((1 + 2 * a) ^ 2 - (1 + 2 * a) * (2 * b) + (2 * b) ^ 2 : ℤ) : ℝ) =
        ((3 ^ d : ℤ) : ℝ) := by
      push_cast
      rw [← h]
      ring
    exact_mod_cast this
  obtain ⟨ε, hε, he⟩ := exists_add_mul_eq_pow (ζ : ℂ) hζ d (1 + 2 * a) (2 * b) ⟨a, by ring⟩
    ⟨b, by ring⟩ hZ
  have h12 : (1 + 2 * (ζ : ℂ)) = Complex.I * (Real.sqrt 3 : ℂ) := by
    rw [hζdef, Units.val_mk0]
    ring
  refine ⟨ε * (-1) ^ (D.numComponentsB - 1), ?_, ?_⟩
  · rcases hε with rfl | rfl <;> rcases neg_one_pow_eq_or ℂ (D.numComponentsB - 1) with h' | h' <;>
      rw [h'] <;> norm_num
  · have he' : (1 + 2 * ((a : ℂ) + b * ζ) : ℂ) = ε * (Complex.I * (Real.sqrt 3 : ℂ)) ^ d := by
      rw [← h12, ← he]
      push_cast
      ring
    rw [he', hudef, Units.val_mk0, neg_pow]
    ring

end LinkPoly
