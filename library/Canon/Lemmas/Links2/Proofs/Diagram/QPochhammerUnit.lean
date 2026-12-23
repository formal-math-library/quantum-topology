/-
The units `(q)_n` in the weights of the vertex sum, and the official `q`-Pochhammer symbol.
-/
import Canon.HabiroRing.QPochhammer
import Canon.Lemmas.ColoredJones.Tail.CrossingWeight

/-!
# The `q`-Pochhammer symbol as a unit

The weights of the coloured vertex sum use `(q)_n` as a unit `Diagram.PD.qUnit φ n` of a ring `R`
with a homomorphism `φ` from the power series in `q`.  The official `(q)_n` is the polynomial
`HabiroRingB.qPochhammer n`.

## Main results

* `val_qUnit`: the unit is the image of the polynomial.
* `eq_qUnit_iff`: it is the only unit with this value.
-/

namespace Published2.Links.QPochhammerUnit

open Polynomial

variable {R : Type*} [CommRing R] (φ : PowerSeries ℤ →+* R) (n : ℕ)

/-- As a power series, the official polynomial `(q)_n` is the product of the factors `1 - q ^ i`. -/
theorem coe_qPochhammer :
    ((HabiroRingB.qPochhammer n : ℤ[X]) : PowerSeries ℤ) = qPochhammerSelf PowerSeries.X n := by
  induction n with
  | zero => simp [HabiroRingB.qPochhammer, qPochhammerSelf]
  | succ n ih =>
    rw [qPochhammerSelf, Finset.prod_Icc_succ_top (by omega), ← qPochhammerSelf, ← ih,
      HabiroRingB.qPochhammer, Finset.prod_range_succ, ← HabiroRingB.qPochhammer]
    simp

/-- The unit `(q)_n` of a ring with a homomorphism from the power series in `q` is the image of the
official polynomial `(q)_n`. -/
theorem val_qUnit :
    (Diagram.PD.qUnit φ n : R) = φ (HabiroRingB.qPochhammer n : ℤ[X]) := by
  rw [coe_qPochhammer]
  rfl

/-- A unit is `(q)_n` exactly when its value is the image of the official polynomial `(q)_n`. -/
theorem eq_qUnit_iff (u : Rˣ) :
    u = Diagram.PD.qUnit φ n ↔ (u : R) = φ (HabiroRingB.qPochhammer n : ℤ[X]) := by
  rw [← val_qUnit, Units.ext_iff]

end Published2.Links.QPochhammerUnit
