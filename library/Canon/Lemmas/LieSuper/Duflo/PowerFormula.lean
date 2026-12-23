/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.DufloDeterminant
import Canon.Lemmas.LieSuper.SymmetricAlgebra

/-!
# The Duflo–Kirillov map of a Lie algebra

For a finite-dimensional Lie algebra `g` in characteristic zero the symmetric algebra is spanned by
the powers of the elements of `g`.  The Duflo–Kirillov map takes `xⁿ` to the value in `U(g)` of the
polynomial that the differential operator `j^(1/2) (d/dx)` makes of `xⁿ`, where `j^(1/2)` is the
square root of the determinant of `sinh (ad x / 2) / (ad x / 2)`.

## Main results

* `LieSuper.dufloKirillov_ι_pow`: the values on powers.
* `LieSuper.eq_dufloKirillov_iff`: they characterize the map.
-/

namespace LieSuper

open PowerSeries Checks.DufloDeterminant Finset

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [AddCommGroup L] [Module k L]
  [FiniteDimensional k L] {g : LieSuperalgebraB k L}

/-- The value of the Duflo–Kirillov map at a power of an even element. -/
theorem dufloKirillov_ι_pow {x : L} (hx : x ∈ g.part 0) (n : ℕ) :
    dufloKirillov g (SuperSymmetricAlgebra.ι g x ^ n) =
      ∑ m ∈ range (n + 1), ((n.descFactorial m : k) * coeff m (alongLine (dufloSqrt g) x)) •
        UniversalEnveloping.ι g x ^ (n - m) := by
  rw [dufloKirillov, LinearMap.comp_apply, diffOp_ι_pow _ hx, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [map_nsmul, map_smul, symmetrization_ι_pow hx, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    alongLine, coeff_mk, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  congr 1
  have h0 : (m.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  field_simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Duflo–Kirillov map of a Lie algebra** `g` is the linear map `S(g) → U(g)` that takes every
power `xⁿ` of an element of `g` to `j^(1/2) (d/dx) xⁿ`, where `j^(1/2)` is the power series in `t`
with constant term one whose square is `det (sinh (t ad x / 2) / (t ad x / 2))`. -/
theorem eq_dufloKirillov_iff (h : ∀ y : L, y ∈ g.part 0) (b : Module.Basis ι k L) {s : k⟦X⟧}
    (hs : X * s = rescale (1 / 2) (exp k) - rescale (-(1 / 2)) (exp k))
    (T : SuperSymmetricAlgebra g →ₗ[k] UniversalEnveloping g) :
    T = dufloKirillov g ↔ ∀ x, ∃ j : k⟦X⟧, constantCoeff j = 1 ∧
      j ^ 2 = (atMatrix s (LinearMap.toMatrix b b (g.bracket x))).det ∧
      ∀ n, T (SuperSymmetricAlgebra.ι g x ^ n) = ∑ m ∈ range (n + 1),
        ((n.descFactorial m : k) * coeff m j) • UniversalEnveloping.ι g x ^ (n - m) := by
  have h1 (x : L) : constantCoeff (alongLine (dufloSqrt g) x) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, alongLine, coeff_mk, pow_zero, dufloSqrt_one]
    simp
  refine ⟨?_, fun hT => ?_⟩
  · rintro rfl x
    exact ⟨_, h1 x, alongLine_dufloSqrt_sq h b hs x, dufloKirillov_ι_pow (h x)⟩
  have h2 (x : L) (n : ℕ) : T (SuperSymmetricAlgebra.ι g x ^ n) =
      dufloKirillov g (SuperSymmetricAlgebra.ι g x ^ n) := by
    obtain ⟨j, hj, hj', hn⟩ := hT x
    obtain rfl | e := sq_eq_sq_iff_eq_or_eq_neg.1
      (hj'.trans (alongLine_dufloSqrt_sq h b hs x).symm)
    · rw [hn, dufloKirillov_ι_pow (h x)]
    · rw [e, map_neg, h1] at hj
      norm_num at hj
  refine LinearMap.ext fun u => (Module.forall_dual_apply_eq_zero_iff k _).1 (fun φ => ?_) |>
    sub_eq_zero.1
  have h3 : φ ∘ₗ (T - dufloKirillov g) = 0 := eq_zero_of_ι_pow h fun x n => by
    rw [LinearMap.comp_apply, LinearMap.sub_apply, h2, sub_self, map_zero]
  exact LinearMap.congr_fun h3 u

end LieSuper
