/-
Products and powers of unit quaternions with prescribed real parts.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Complex.Basic

/-!
# Unit quaternions with prescribed real parts

A unit quaternion with real part `cos θ` is conjugate in a commutative subalgebra to
`exp (θ i)`, so that its powers are known.  A unit quaternion `P` is the product of unit
quaternions with real parts `a` and `b` as soon as `a² + b² + c² ≤ 1 + 2abc` for `c = re P`: this
is the spherical triangle inequality.

## Main results

* `Quaternion.exists_algHom_exp_eq`: a unit quaternion with real part `cos θ` is the image of
  `exp (θ i)` by an algebra map from the complex numbers.
* `Quaternion.pow_eq_neg_one_pow_of_re_eq_cos`: its power when `q θ` is a multiple of `π`.
* `Quaternion.exists_mul_eq_of_re`: the spherical triangle.
-/

open Quaternion Real

noncomputable section

namespace Quaternion

/-- A unit quaternion with real part `cos θ` is the image of `exp (θ i)` by some map of real
algebras from the complex numbers. -/
theorem exists_algHom_exp_eq {X : ℍ[ℝ]} (hX : normSq X = 1) {θ : ℝ} (hre : X.re = cos θ) :
    ∃ φ : ℂ →ₐ[ℝ] ℍ[ℝ], φ (Complex.exp (θ * Complex.I)) = X := by
  rw [normSq_def', hre] at hX
  have him : X.imI ^ 2 + X.imJ ^ 2 + X.imK ^ 2 = sin θ ^ 2 := by
    linarith [sin_sq_add_cos_sq θ]
  obtain ⟨u, v, w, hu, hXi, hXj, hXk⟩ : ∃ u v w : ℝ, u ^ 2 + v ^ 2 + w ^ 2 = 1 ∧
      sin θ * u = X.imI ∧ sin θ * v = X.imJ ∧ sin θ * w = X.imK := by
    by_cases hs : sin θ = 0
    · have h0 : X.imI ^ 2 + X.imJ ^ 2 + X.imK ^ 2 = 0 := by rw [him, hs]; norm_num
      refine ⟨1, 0, 0, by norm_num, ?_, ?_, ?_⟩ <;> rw [hs, zero_mul] <;>
        nlinarith [sq_nonneg X.imI, sq_nonneg X.imJ, sq_nonneg X.imK]
    · refine ⟨X.imI / sin θ, X.imJ / sin θ, X.imK / sin θ, ?_, by field_simp, by field_simp,
        by field_simp⟩
      field_simp
      exact him
  obtain ⟨I', h0, h1, h2, h3⟩ : ∃ I' : ℍ[ℝ], I'.re = 0 ∧ I'.imI = u ∧ I'.imJ = v ∧ I'.imK = w :=
    ⟨⟨0, u, v, w⟩, rfl, rfl, rfl, rfl⟩
  have hI : I' * I' = -1 := by
    apply Quaternion.ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, h0, h1, h2, h3]
    · linarith
    all_goals ring
  refine ⟨Complex.lift ⟨I', hI⟩, ?_⟩
  rw [Complex.lift_apply, Complex.liftAux_apply, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  apply Quaternion.ext <;> simp [h0, h1, h2, h3, hre, hXi, hXj, hXk]

/-- If the real part of a unit quaternion is `cos (k π / q)` then its power `q` is `(-1) ^ k`. -/
theorem pow_eq_neg_one_pow_of_re_eq_cos {X : ℍ[ℝ]} (hX : normSq X = 1) {q : ℕ} (hq : q ≠ 0)
    {k : ℕ} (hre : X.re = cos (k * π / q)) : X ^ q = (-1) ^ k := by
  obtain ⟨φ, rfl⟩ := exists_algHom_exp_eq hX hre
  rw [← map_pow, ← Complex.exp_nat_mul]
  have h : (q : ℂ) * ((k * π / q : ℝ) * Complex.I) = k * (π * Complex.I) := by
    have : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    push_cast
    field_simp
  rw [h, Complex.exp_nat_mul, Complex.exp_pi_mul_I, map_pow, map_neg, map_one]

/-- A point of space has a unit vector orthogonal to it. -/
theorem exists_unit_orthogonal (x y z : ℝ) :
    ∃ u v w : ℝ, u ^ 2 + v ^ 2 + w ^ 2 = 1 ∧ u * x + v * y + w * z = 0 := by
  by_cases h : x ^ 2 + y ^ 2 = 0
  · refine ⟨1, 0, 0, by norm_num, ?_⟩
    nlinarith [sq_nonneg x, sq_nonneg y]
  · have hs : √(x ^ 2 + y ^ 2) ≠ 0 := by positivity
    refine ⟨-y / √(x ^ 2 + y ^ 2), x / √(x ^ 2 + y ^ 2), 0, ?_, by field_simp; ring⟩
    field_simp
    rw [sq_sqrt (by positivity)]
    ring

/-- The spherical triangle: if `a² + b² + c² ≤ 1 + 2abc` then a unit quaternion with real part `c`
is a product of unit quaternions with real parts `a` and `b`. -/
theorem exists_mul_eq_of_re {P : ℍ[ℝ]} (hP : normSq P = 1) {a b : ℝ} (ha : a ^ 2 ≤ 1)
    (h : a ^ 2 + b ^ 2 + P.re ^ 2 ≤ 1 + 2 * a * b * P.re) :
    ∃ X Y : ℍ[ℝ], normSq X = 1 ∧ X.re = a ∧ normSq Y = 1 ∧ Y.re = b ∧ X * Y = P := by
  suffices H : ∃ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 - a ^ 2 ∧
      x * P.imI + y * P.imJ + z * P.imK = b - a * P.re by
    obtain ⟨x, y, z, hn, hd⟩ := H
    obtain ⟨X, h0, h1, h2, h3⟩ : ∃ X : ℍ[ℝ], X.re = a ∧ X.imI = x ∧ X.imJ = y ∧ X.imK = z :=
      ⟨⟨a, x, y, z⟩, rfl, rfl, rfl, rfl⟩
    have hX : normSq X = 1 := by rw [normSq_def', h0, h1, h2, h3]; linarith
    refine ⟨X, star X * P, hX, h0, ?_, ?_, ?_⟩
    · rw [map_mul, normSq_star, hX, hP, one_mul]
    · simp [re_mul, h0, h1, h2, h3]
      linarith
    · rw [← mul_assoc, Quaternion.self_mul_star, hX, coe_one, one_mul]
  rw [normSq_def'] at hP
  obtain ⟨u, v, w, hu, huP⟩ := exists_unit_orthogonal P.imI P.imJ P.imK
  by_cases hc : P.imI ^ 2 + P.imJ ^ 2 + P.imK ^ 2 = 0
  · have hsq : (b - a * P.re) ^ 2 ≤ 0 := by nlinarith
    have hb : b = a * P.re := by nlinarith [sq_nonneg (b - a * P.re)]
    refine ⟨√(1 - a ^ 2) * u, √(1 - a ^ 2) * v, √(1 - a ^ 2) * w, ?_, ?_⟩
    · linear_combination (√(1 - a ^ 2)) ^ 2 * hu + sq_sqrt (by linarith : 0 ≤ 1 - a ^ 2)
    · linear_combination √(1 - a ^ 2) * huP - hb
  · set r := P.imI ^ 2 + P.imJ ^ 2 + P.imK ^ 2 with hr
    set d := (b - a * P.re) / r with hd
    have hdr : d * r = b - a * P.re := by rw [hd]; field_simp
    have hrpos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hc)
    have hpos : 0 ≤ 1 - a ^ 2 - d ^ 2 * r := by
      have h2 : (d * r) ^ 2 ≤ (1 - a ^ 2) * r := by
        rw [hdr, show r = 1 - P.re ^ 2 by rw [hr]; linarith]
        nlinarith
      nlinarith [mul_pos hrpos hrpos]
    set s := √(1 - a ^ 2 - d ^ 2 * r)
    refine ⟨d * P.imI + s * u, d * P.imJ + s * v, d * P.imK + s * w, ?_, ?_⟩
    · linear_combination s ^ 2 * hu + 2 * d * s * huP + sq_sqrt hpos - d ^ 2 * hr
    · linear_combination s * huP + hdr - d * hr

end Quaternion
