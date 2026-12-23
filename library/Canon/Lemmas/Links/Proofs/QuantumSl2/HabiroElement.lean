import Canon.CGP.Scalars
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Twist
import Canon.RepresentationTheory.QuantumGroup.Habiro.PSubmodule
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Habiro's elements `Pₙ` and the symbols `{i}`

Habiro's polynomials `Pₙ = ∏_{i < n} (V₁ - v ^ (2i+1) - v ^ (-2i-1))` are written with powers of the
inverse unit in `QuantumSl2.habiroP` and with negative powers in `Canon.habiroP`. They are equal.

The symbol `{i} = v ^ i - v ^ (-i)` occurs at an arbitrary unit `v` of a commutative ring, with an
integer `i` (`Canon.qBrace`), and at the root of unity `q = exp (πi/r)`, with a complex number
(`CGP.qBrace`). Over the complex numbers the first one at `v = q ^ x` is the second one at `i x`,
and every nonzero complex number is a power `q ^ x`; so each of the two symbols determines the
other.

## Main results

* `Published.Links.QuantumSl2.habiroP_eq`: Habiro's polynomials agree.
* `Published.Links.QuantumSl2.qBrace_eq`: the symbols `{i}` agree at `q = exp (πi/r)`.
* `Published.Links.QuantumSl2.qBrace_qPow`: they agree at every power of `q`.
* `Published.Links.QuantumSl2.qBrace_eq_balancedNum`: the symbol `{i}` at a unit of a ring is the
  one from which Habiro's quantum integers are built.
-/

open Polynomial

namespace Published.Links.QuantumSl2

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- **Habiro's polynomials `Canon.habiroP` and `QuantumSl2.habiroP` agree**, at every unit `v` of a
commutative ring and for every natural number `n`. -/
theorem habiroP_eq (n : ℕ) : Canon.habiroP v n = _root_.QuantumSl2.habiroP v n := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : (2 * (i : ℤ) + 1) = ((2 * i + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

/-- The symbol `{i} = v ^ i - v ^ (-i)` of `Canon.qBrace` is the number `balancedNum v i` from which
the balanced quantum integers are built. -/
theorem qBrace_eq_balancedNum (i : ℤ) : Canon.qBrace v i = balancedNum v i :=
  rfl

/-- The power `q ^ x` of the root of unity `q = exp (πi/r)`, as a unit of the complex numbers. -/
noncomputable def qPowUnit (r : ℕ) (x : ℂ) : ℂˣ :=
  Units.mk0 (CGP.qPow r x) (Complex.exp_ne_zero _)

@[simp]
theorem val_qPowUnit (r : ℕ) (x : ℂ) : (qPowUnit r x : ℂ) = CGP.qPow r x :=
  rfl

/-- Integer powers of `q ^ x` are complex powers of `q`. -/
theorem qPowUnit_zpow (r : ℕ) (x : ℂ) (i : ℤ) : qPowUnit r x ^ i = qPowUnit r (i * x) := by
  ext
  rw [Units.val_zpow_eq_zpow_val, val_qPowUnit, val_qPowUnit, CGP.qPow, CGP.qPow,
    ← Complex.exp_int_mul]
  congr 1
  ring

/-- The symbol `{i}` of `Canon.qBrace` at the complex number `q ^ x`, where `q = exp (πi/r)`, is the
symbol `{i x}` of `CGP.qBrace`. -/
theorem qBrace_qPow (r : ℕ) (x : ℂ) (i : ℤ) :
    Canon.qBrace (qPowUnit r x) i = CGP.qBrace r (i * x) := by
  rw [Canon.qBrace, qPowUnit_zpow, qPowUnit_zpow, CGP.qBrace, val_qPowUnit, val_qPowUnit,
    Int.cast_neg, neg_mul]

/-- **The symbols `{i}` of `Canon.qBrace` and `CGP.qBrace` agree** where both are defined: at the
root of unity `q = exp (πi/r)` and for every integer `i`. -/
theorem qBrace_eq (r : ℕ) (i : ℤ) : Canon.qBrace (qPowUnit r 1) i = CGP.qBrace r i := by
  rw [qBrace_qPow, mul_one]

/-- The symbol `{x}` of `CGP.qBrace` for a complex number `x` is the symbol `{1}` of `Canon.qBrace`
at `q ^ x`. -/
theorem qBrace_one (r : ℕ) (x : ℂ) : Canon.qBrace (qPowUnit r x) 1 = CGP.qBrace r x := by
  rw [qBrace_qPow, Int.cast_one, one_mul]

/-- Every nonzero complex number is a power of `q = exp (πi/r)`. So `qBrace_qPow` gives the values
of `Canon.qBrace` at all units of the complex numbers. -/
theorem exists_qPowUnit_eq {r : ℕ} (hr : r ≠ 0) (w : ℂˣ) : ∃ x, qPowUnit r x = w := by
  refine ⟨r * Complex.log w / (Real.pi * Complex.I), Units.ext ?_⟩
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [val_qPowUnit, CGP.qPow]
  conv_rhs => rw [← Complex.exp_log w.ne_zero]
  congr 1
  field_simp

end Published.Links.QuantumSl2
