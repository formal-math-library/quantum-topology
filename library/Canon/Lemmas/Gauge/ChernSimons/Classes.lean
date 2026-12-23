/-
Classes of real and of complex numbers modulo the integers.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Classes of real and of complex numbers modulo the integers

The values of the Chern–Simons functional are classes in `ℝ / ℤ`, while the functional itself is
a complex number.  This file compares the classes of a number in `ℝ / ℤ` and in `ℂ / ℤ`.

* `Gauge.coe_eq_coe_ofReal_iff`: a complex number has the class of a real number `x` in `ℂ / ℤ`
  exactly when it is a real number whose class in `ℝ / ℤ` is that of `x`.
* `Gauge.coe_one_half_ne_zero`, `Gauge.coe_neg_one_half`: the class of `1 / 2` in `ℝ / ℤ` is not
  zero, and it is the class of `-1 / 2`.
-/

namespace Gauge

/-- Two real numbers have the same class in `ℝ / ℤ` exactly when they differ by an integer. -/
theorem coe_eq_coe_iff_exists_int (x y : ℝ) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ ∃ k : ℤ, y = x + k := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun k => ?_
  rw [zsmul_eq_mul, mul_one]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- The class of `1 / 2` in `ℝ / ℤ` is not zero. -/
theorem coe_one_half_ne_zero : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (coe_eq_coe_iff_exists_int (1 / 2) 0).1 h
  have h2 : (2 * k : ℝ) = -1 := by linarith
  have h3 : (2 * k : ℤ) = -1 := by exact_mod_cast h2
  omega

/-- The classes of `-1 / 2` and of `1 / 2` in `ℝ / ℤ` are equal. -/
theorem coe_neg_one_half :
    ((-(1 / 2) : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
  (coe_eq_coe_iff_exists_int _ _).2 ⟨1, by norm_num⟩

/-- A complex number `z` has the class of the real number `x` in `ℂ / ℤ` exactly when `z` is a
real number whose class in `ℝ / ℤ` is that of `x`. -/
theorem coe_eq_coe_ofReal_iff (z : ℂ) (x : ℝ) :
    (z : AddCircle (1 : ℂ)) = ((x : ℂ) : AddCircle (1 : ℂ)) ↔
      ∃ y : ℝ, z = y ∧ (y : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [zsmul_eq_mul, mul_one] at hk
    refine ⟨x - k, ?_, (coe_eq_coe_iff_exists_int _ _).2 ⟨k, by ring⟩⟩
    push_cast
    rw [hk]
    ring
  · rintro ⟨y, rfl, h⟩
    obtain ⟨k, hk⟩ := (coe_eq_coe_iff_exists_int _ _).1 h
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul, mul_one, hk]
    push_cast
    ring

end Gauge
