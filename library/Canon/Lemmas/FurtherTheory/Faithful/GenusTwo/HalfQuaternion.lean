/-
Square roots of quaternions and commutators.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Quaternion

/-!
# Commutators of unit quaternions

Two unit quaternions `a`, `b` with `a b + b a` not real negative are conjugated, by a square root of
that sum, to two whose commutator is the square of a quaternion that depends only on the imaginary
quaternion `a b - b a`.  This makes a product of commutators equal to `1` exactly when the sum of
these imaginary quaternions vanishes.

## Main definitions

* `FurtherTheory.Faithful.Tip.half`: the square root of a quaternion, divided by its norm.

## Main results

* `FurtherTheory.Faithful.Tip.half_mul_half`
-/

open Quaternion Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Tip

/-- A unit quaternion times its conjugate. -/
theorem mul_star_of_norm {a : ℍ[ℝ]} (ha : ‖a‖ = 1) : a * star a = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ha, mul_one,
    Quaternion.coe_one]

/-- The conjugate of a unit quaternion times the quaternion. -/
theorem star_mul_of_norm {a : ℍ[ℝ]} (ha : ‖a‖ = 1) : star a * a = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ha, mul_one,
    Quaternion.coe_one]

/-- The unit quaternion with non-negative real part whose square is `q / ‖q‖`. -/
def half (q : ℍ[ℝ]) : ℍ[ℝ] :=
  ‖(‖q‖ : ℍ[ℝ]) + q‖⁻¹ • ((‖q‖ : ℍ[ℝ]) + q)

variable {q : ℍ[ℝ]}

theorem norm_half (h : (‖q‖ : ℍ[ℝ]) + q ≠ 0) : ‖half q‖ = 1 := by
  rw [half, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem half_mul_half (h : (‖q‖ : ℍ[ℝ]) + q ≠ 0) : half q * half q = ‖q‖⁻¹ • q := by
  have hq : ‖q‖ ≠ 0 := fun h0 => h (by rw [norm_eq_zero.1 h0]; simp)
  have h1 : ((‖q‖ : ℍ[ℝ]) + q) * ((‖q‖ : ℍ[ℝ]) + q) = (2 * (‖q‖ + q.re)) • q := by
    have hn := Quaternion.normSq_eq_norm_mul_self q
    rw [Quaternion.normSq_def'] at hn
    ext <;> simp <;> nlinarith
  have h2 : ‖(‖q‖ : ℍ[ℝ]) + q‖ * ‖(‖q‖ : ℍ[ℝ]) + q‖ = ‖q‖ * (2 * (‖q‖ + q.re)) := by
    have hn := Quaternion.normSq_eq_norm_mul_self q
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    rw [Quaternion.normSq_def'] at hn
    simp
    nlinarith
  have h3 : ‖(‖q‖ : ℍ[ℝ]) + q‖ ≠ 0 := norm_ne_zero_iff.2 h
  have h4 : 2 * (‖q‖ + q.re) ≠ 0 := fun h0 => h3 (mul_self_eq_zero.1 (by rw [h2, h0, mul_zero]))
  rw [half, smul_mul_smul_comm, h1, smul_smul, ← mul_inv, h2, mul_inv, mul_assoc,
    inv_mul_cancel₀ h4, mul_one]

theorem commute_half (q : ℍ[ℝ]) : Commute (half q) q :=
  (((Quaternion.coe_commute _ q).add_left (Commute.refl q)).smul_left _)

theorem commute_half_of_commute {c : ℍ[ℝ]} (h : Commute c q) : Commute c (half q) :=
  (((Quaternion.coe_commute _ c).symm.add_right h).smul_right _)

theorem half_conj {k : ℍ[ℝ]} (hk : ‖k‖ = 1) (q : ℍ[ℝ]) :
    half (k * q * star k) = k * half q * star k := by
  have h1 : ‖k * q * star k‖ = ‖q‖ := by simp [hk]
  have h2 : (‖q‖ : ℍ[ℝ]) + k * q * star k = k * ((‖q‖ : ℍ[ℝ]) + q) * star k := by
    rw [mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc (‖q‖ : ℍ[ℝ]), mul_star_of_norm hk,
      mul_one]
  have h3 : ‖k * ((‖q‖ : ℍ[ℝ]) + q) * star k‖ = ‖(‖q‖ : ℍ[ℝ]) + q‖ := by simp [hk]
  rw [half, half, h1, h2, h3, mul_smul_comm, smul_mul_assoc]

theorem mul_half_of_mul {v : ℍ[ℝ]} (h : v * q = star q * v) : v * half q = star (half q) * v := by
  rw [half, Quaternion.star_smul, mul_smul_comm, smul_mul_assoc, mul_add, h, star_add, add_mul,
    Quaternion.star_coe, Quaternion.coe_commutes]

theorem half_mul_self {u : ℍ[ℝ]} (hu : ‖u‖ = 1) (h : 0 < u.re) : half (u * u) = u := by
  have h1 : ((‖u * u‖ : ℝ) : ℍ[ℝ]) + u * u = (2 * u.re) • u := by
    have hn := Quaternion.normSq_eq_norm_mul_self u
    rw [Quaternion.normSq_def', hu] at hn
    rw [norm_mul, hu]
    ext <;> simp <;> nlinarith
  have h2 : ‖(2 * u.re) • u‖ = 2 * u.re := by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
  rw [half, h1, h2, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem contDiffAt_half (h : (‖q‖ : ℍ[ℝ]) + q ≠ 0) : ContDiffAt ℝ ∞ half q := by
  have hq : q ≠ 0 := fun h0 => h (by rw [h0]; simp)
  have h1 : ContDiffAt ℝ ∞ (fun p : ℍ[ℝ] => ((‖p‖ : ℝ) : ℍ[ℝ]) + p) q := by
    refine ContDiffAt.add ?_ contDiffAt_id
    have h2 : (fun p : ℍ[ℝ] => ((‖p‖ : ℝ) : ℍ[ℝ])) = fun p => ‖p‖ • (1 : ℍ[ℝ]) := by
      funext p
      ext <;> simp
    rw [h2]
    exact (contDiffAt_norm ℝ hq).smul contDiffAt_const
  exact ((h1.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul h1

/-- Half of the sum of the two products of two quaternions. -/
def sym (a b : ℍ[ℝ]) : ℍ[ℝ] := (2⁻¹ : ℝ) • (a * b + b * a)

/-- Half of the difference of the two products of two quaternions: the vector product of their
imaginary parts. -/
def alt (a b : ℍ[ℝ]) : ℍ[ℝ] := (2⁻¹ : ℝ) • (a * b - b * a)

/-- The unit quaternion that conjugates a pair. -/
def root (a b : ℍ[ℝ]) : ℍ[ℝ] := half (sym a b)

/-- The conjugating quaternion commutes with half of the sum of the products. -/
theorem commute_root (a b : ℍ[ℝ]) : Commute (root a b) (sym a b) := commute_half _

variable {a b k : ℍ[ℝ]}

theorem sym_add_alt (a b : ℍ[ℝ]) : sym a b + alt a b = a * b := by
  rw [sym, alt, ← smul_add, add_add_sub_cancel, ← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

theorem sym_sub_alt (a b : ℍ[ℝ]) : sym a b - alt a b = b * a := by
  rw [sym, alt, ← smul_sub, add_sub_sub_cancel, ← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

theorem re_alt (a b : ℍ[ℝ]) : (alt a b).re = 0 := by
  simp [alt]
  ring

theorem star_alt (a b : ℍ[ℝ]) : star (alt a b) = -alt a b := by
  ext <;> simp [re_alt]

theorem alt_mul_sym (a b : ℍ[ℝ]) : alt a b * sym a b = star (sym a b) * alt a b := by
  ext <;> simp [alt, sym] <;> ring

theorem alt_mul_star_sym (a b : ℍ[ℝ]) : alt a b * star (sym a b) = sym a b * alt a b := by
  ext <;> simp [alt, sym] <;> ring

theorem sym_conj (hk : ‖k‖ = 1) (a b : ℍ[ℝ]) :
    sym (k * a * star k) (k * b * star k) = k * sym a b * star k := by
  have h (a b : ℍ[ℝ]) : k * a * star k * (k * b * star k) = k * (a * b) * star k := by
    rw [mul_assoc (k * a), ← mul_assoc (star k), ← mul_assoc (star k), star_mul_of_norm hk, one_mul,
      mul_assoc k a, mul_assoc k (a * b), mul_assoc a]
  rw [sym, sym, h, h, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]

theorem alt_conj (hk : ‖k‖ = 1) (a b : ℍ[ℝ]) :
    alt (k * a * star k) (k * b * star k) = k * alt a b * star k := by
  have h (a b : ℍ[ℝ]) : k * a * star k * (k * b * star k) = k * (a * b) * star k := by
    rw [mul_assoc (k * a), ← mul_assoc (star k), ← mul_assoc (star k), star_mul_of_norm hk, one_mul,
      mul_assoc k a, mul_assoc k (a * b), mul_assoc a]
  rw [alt, alt, h, h, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]

/-- The norms of the two parts of a product of unit quaternions. -/
theorem norm_sym_add_norm_alt (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖sym a b‖ * ‖sym a b‖ + ‖alt a b‖ * ‖alt a b‖ = 1 := by
  have h := parallelogram_law_with_norm ℝ (sym a b) (alt a b)
  rw [sym_add_alt, sym_sub_alt, norm_mul, norm_mul, ha, hb] at h
  linarith

/-- The norm of the sum of a real number and an imaginary quaternion. -/
theorem norm_coe_add_mul_self {v : ℍ[ℝ]} (hv : v.re = 0) (n : ℝ) :
    ‖(n : ℍ[ℝ]) + v‖ * ‖(n : ℍ[ℝ]) + v‖ = n * n + ‖v‖ * ‖v‖ := by
  simp only [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [hv]
  ring

/-- The quaternion whose square is the commutator of the conjugated pair. -/
def commRoot (a b : ℍ[ℝ]) : ℍ[ℝ] := (‖sym a b‖ : ℍ[ℝ]) + alt a b

theorem norm_commRoot (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖commRoot a b‖ = 1 := by
  have h := norm_coe_add_mul_self (re_alt a b) ‖sym a b‖
  rw [norm_sym_add_norm_alt ha hb] at h
  exact (mul_self_eq_one_iff.1 h).resolve_right fun h => by
    linarith [norm_nonneg ((‖sym a b‖ : ℍ[ℝ]) + alt a b)]

theorem re_commRoot (a b : ℍ[ℝ]) : (commRoot a b).re = ‖sym a b‖ := by
  simp [commRoot, re_alt]

/-- **The commutator of the conjugated pair** is a square. -/
theorem star_root_mul_comm_mul_root (h : (‖sym a b‖ : ℍ[ℝ]) + sym a b ≠ 0) :
    star (root a b) * (a * b * star a * star b) * root a b = commRoot a b * commRoot a b := by
  have h0 : ‖sym a b‖ ≠ 0 := fun h0 => h (by rw [norm_eq_zero.1 h0]; simp)
  have h1 : a * b * star a * star b = (sym a b + alt a b) * (star (sym a b) + alt a b) := by
    rw [sym_add_alt, mul_assoc (a * b), ← star_mul b a, ← sym_sub_alt a b, star_sub, star_alt,
      sub_neg_eq_add]
  have h2 : alt a b * root a b = star (root a b) * alt a b := mul_half_of_mul (alt_mul_sym a b)
  have h3 : star (root a b) * root a b = 1 := star_mul_of_norm (norm_half h)
  have h4 : star (root a b) * star (root a b) = ‖sym a b‖⁻¹ • star (sym a b) := by
    rw [← star_mul, root, half_mul_half h, Quaternion.star_smul]
  have h5 : Commute (root a b) (sym a b) := commute_half _
  have h6 : star (sym a b) * sym a b = ((‖sym a b‖ * ‖sym a b‖ : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
  have h6' : sym a b * star (sym a b) = ((‖sym a b‖ * ‖sym a b‖ : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  have h9 := alt_mul_star_sym a b
  have h3' : root a b * star (root a b) = 1 := mul_star_of_norm (norm_half h)
  rw [h1, commRoot]
  set s := sym a b
  set v := alt a b
  set k := root a b
  set n := ‖s‖
  have h7 : star k * s = s * star k := by
    calc star k * s = star k * (s * k) * star k := by rw [mul_assoc, mul_assoc, h3', mul_one]
      _ = s * star k := by rw [← h5.eq, ← mul_assoc, h3, one_mul]
  have h8 : v * star k = k * v := by
    calc v * star k = k * (star k * v) * star k := by rw [← mul_assoc k, h3', one_mul]
      _ = k * v := by rw [← h2, mul_assoc, mul_assoc, h3', mul_one]
  have h10 : star k * (s * v) * k = (n : ℍ[ℝ]) * v := by
    calc star k * (s * v) * k = star k * s * (v * k) := by simp only [mul_assoc]
      _ = star k * star k * s * v := by
        rw [h2, mul_assoc (star k) s, ← mul_assoc s, ← h7]
        simp only [mul_assoc]
      _ = (n : ℍ[ℝ]) * v := by
        rw [h4, smul_mul_assoc, h6, Quaternion.coe_mul, ← Quaternion.coe_mul_eq_smul, ← mul_assoc,
          ← Quaternion.coe_mul, inv_mul_cancel₀ h0, Quaternion.coe_one, one_mul]
  have h11 : star k * (v * v) * k = v * v := by
    calc star k * (v * v) * k = star k * (v * (v * k)) := by simp only [mul_assoc]
      _ = v * v := by rw [h2, ← mul_assoc v, h8, ← mul_assoc, ← mul_assoc, h3, one_mul]
  have h12 : star k * (s * star s) * k = (n : ℍ[ℝ]) * n := by
    rw [h6', ← Quaternion.coe_commutes, mul_assoc, h3, mul_one, Quaternion.coe_mul]
  calc star k * ((s + v) * (star s + v)) * k
      = star k * (s * star s) * k + (star k * (s * v) * k + star k * (v * star s) * k) +
        star k * (v * v) * k := by simp only [mul_add, add_mul]; abel
    _ = (n + v) * (n + v) := by
      rw [h9, h10, h11, h12, mul_add, add_mul, add_mul, ← Quaternion.coe_commutes n v]
      abel

end FurtherTheory.Faithful.Tip

end
