/-
Derivations of the coefficients of a Laurent series, and series over the genus.
-/
import Canon.Lemmas.TopologicalVertex.Continuation.RationalPair
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Derivations of the coefficients, and series over the genus

A derivation of a ring acts on the coefficients of the Laurent series over it, again as a
derivation.  The series `∑_g (-1)^(g-1) N_g x^(2g)` of a sequence of numbers turns the sum over the
ways to share out the genus into the negative of the product.

## Main definitions

* `GromovWitten.AnyLift.coeffDerivation`: the derivation of the coefficients.
* `GromovWitten.AnyLift.genusSeries`: the series of a sequence of numbers.
-/

noncomputable section

open Finset TopologicalVertex.Continuation

namespace GromovWitten.AnyLift

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- **A derivation acting on the coefficients** of Laurent series. -/
def coeffDerivation (D : Derivation ℚ K K) : Derivation ℚ (LaurentSeries K) (LaurentSeries K) :=
  let E : LaurentSeries K →+ LaurentSeries K :=
    { toFun f := f.map D
      map_zero' := by ext; simp
      map_add' f g := by ext; simp }
  .mk' (@AddMonoidHom.toRatLinearMap _ _ _ Algebra.toModule _ _ E) fun f g => by
    have h : ∀ f : LaurentSeries K, (f.map D).support ⊆ f.support := fun f =>
      Function.support_comp_subset (map_zero D) f.coeff
    ext n
    change D ((f * g).coeff n) = (f * g.map D + g * f.map D).coeff n
    rw [mul_comm g, HahnSeries.coeff_add, HahnSeries.coeff_mul,
      HahnSeries.coeff_mul_right' g.isPWO_support (h g),
      HahnSeries.coeff_mul_left' f.isPWO_support (h f), map_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by
      simp only [Derivation.leibniz, smul_eq_mul, HahnSeries.map_coeff]
      ring

@[simp] theorem coeff_coeffDerivation (D : Derivation ℚ K K) (f : LaurentSeries K) (n : ℤ) :
    (coeffDerivation D f).coeff n = D (f.coeff n) :=
  rfl

section Genus

variable {K : Type*} [Field K]

/-- **The series over the genus** `∑_g (-1)^(g-1) N_g x^(2g)`. -/
def genusSeries (N : ℕ → K) : LaurentSeries K :=
  toLaurent (PowerSeries.mk fun j => if Even j then (-1) ^ (j / 2 + 1) * N (j / 2) else 0)

/-- It is the value of the generating series at `-x^2`, with the opposite sign. -/
theorem genusSeries_eq (N : ℕ → K) : genusSeries N =
    -toLaurent (PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-1) (.mk N))) := by
  rw [genusSeries, ← map_neg]
  refine congrArg _ (PowerSeries.ext fun n => ?_)
  rw [map_neg, PowerSeries.coeff_expand, PowerSeries.coeff_mk]
  simp only [even_iff_two_dvd, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  split_ifs <;> ring

/-- **The product of two series** is the sum over the ways to share out the genus. -/
theorem genusSeries_mul (f g : ℕ → K) : genusSeries f * genusSeries g =
    -genusSeries fun n => ∑ p ∈ antidiagonal n, f p.1 * g p.2 := by
  have h : PowerSeries.mk (fun n => ∑ p ∈ antidiagonal n, f p.1 * g p.2) =
      PowerSeries.mk f * PowerSeries.mk g := PowerSeries.ext fun n => by
    simp [PowerSeries.coeff_mul]
  simp only [genusSeries_eq, h, map_mul]
  ring

/-- One genus more. -/
theorem genusSeries_succ (N : ℕ → K) : genusSeries (fun g => if 0 < g then N (g - 1) else 0) =
    -HahnSeries.single 2 1 * genusSeries N := by
  have h : PowerSeries.mk (fun g => if 0 < g then N (g - 1) else 0) =
      PowerSeries.X * PowerSeries.mk N := PowerSeries.ext fun n => by
    cases n <;> simp [PowerSeries.coeff_succ_X_mul]
  simp only [genusSeries_eq, h, map_mul, PowerSeries.rescale_X, PowerSeries.expand_X,
    PowerSeries.expand_C, map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C]
  rw [HahnSeries.single_pow, one_pow, map_neg, map_one, show (2 : ℕ) • (1 : ℤ) = 2 from rfl]
  ring

theorem genusSeries_add (f g : ℕ → K) :
    genusSeries (fun n => f n + g n) = genusSeries f + genusSeries g := by
  rw [genusSeries, genusSeries, genusSeries, ← map_add]
  refine congrArg _ (PowerSeries.ext fun n => ?_)
  simp only [map_add, PowerSeries.coeff_mk]
  split_ifs <;> ring

theorem genusSeries_const_mul (c : K) (f : ℕ → K) :
    genusSeries (fun n => c * f n) = HahnSeries.C c * genusSeries f := by
  rw [genusSeries, genusSeries, ← HahnSeries.ofPowerSeries_C, ← map_mul]
  refine congrArg _ (PowerSeries.ext fun n => ?_)
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  split_ifs <;> ring

theorem coeffDerivation_genusSeries [Algebra ℚ K] (D : Derivation ℚ K K) (N : ℕ → K) :
    coeffDerivation D (genusSeries N) = genusSeries fun g => D (N g) := by
  ext n
  rw [coeff_coeffDerivation, genusSeries, genusSeries, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs
  · exact map_zero D
  · rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs
    · rcases neg_one_pow_eq_or K (n.natAbs / 2 + 1) with h | h <;> simp [h]
    · exact map_zero D

end Genus

end GromovWitten.AnyLift
