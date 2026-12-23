import Canon.Lemmas.TopologicalVertex.Continuation.PointSeries

/-!
# The coefficients of the power sums at `q^(ν+ρ)`

With `q = e^x` the power sum `p_b` at `q^(ν+ρ)` is a Laurent series in `b x`, so its coefficients
are powers of `b` times numbers that depend on the diagram `ν` alone.  Transposition of `ν` changes
the sign of every other one.

## Main definitions

* `GromovWitten.AnyLift.pointCoeff`: the numbers.

## Main results

* `GromovWitten.AnyLift.coeff_pointSum`: the coefficients.
* `GromovWitten.AnyLift.pointCoeff_transpose`: the transposed diagram.
-/

noncomputable section

open PowerSeries TopologicalVertex.Continuation
open Homfly.TorusKnot (varsigma varsigma_ne_zero varsigma_zero)

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The power sum at `q^(ν+ρ)`, times its argument. -/
def pointRatio (K : Type*) [Field K] [Algebra ℚ K] (ν : YoungDiagram) : PowerSeries K :=
  pointSeries ν 1 * invOfUnit (sinhSeries 1) 1

/-- The power sum at `q^(ν+ρ)` as a rescaled series. -/
theorem single_mul_pointSum (ν : YoungDiagram) {a : K} (ha : a ≠ 0) :
    HahnSeries.single (1 : ℤ) a * pointSum ν a =
      HahnSeries.ofPowerSeries ℤ K (rescale a (pointRatio K ν)) := by
  have h := varsigma_mul_pointSum ν ha 1
  have hv : varsigma (a * 1) = HahnSeries.single (1 : ℤ) a *
      HahnSeries.ofPowerSeries ℤ K (rescale a (sinhSeries 1)) := by
    rw [← ofPowerSeries_varsigmaSeries, ← rescale_varsigmaSeries, ← X_mul_sinhSeries, map_mul,
      rescale_X, map_mul, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X,
      HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  have hi : HahnSeries.ofPowerSeries ℤ K (rescale a (sinhSeries 1)) *
      HahnSeries.ofPowerSeries ℤ K (rescale a (invOfUnit (sinhSeries 1) 1)) = 1 := by
    rw [← map_mul, ← map_mul, mul_invOfUnit _ _ (by simp), map_one, map_one]
  rw [pointRatio, map_mul, map_mul, ← h, hv]
  linear_combination -(HahnSeries.single (1 : ℤ) a * pointSum ν a) * hi

/-- The number in front of `b ^ n x ^ n` in the power sum `p_b` at `q^(ν+ρ)`. -/
def pointCoeff (K : Type*) [Field K] [Algebra ℚ K] (ν : YoungDiagram) (n : ℕ) : K :=
  coeff n (pointRatio K ν)

/-- **The coefficients of a power sum** at `q^(ν+ρ)`. -/
theorem coeff_pointSum (ν : YoungDiagram) {a : K} (ha : a ≠ 0) (n : ℕ) :
    (pointSum ν a).coeff ((n : ℤ) - 1) = a ^ n * pointCoeff K ν n / a := by
  have h := congrArg (fun f : LaurentSeries K => f.coeff (n : ℤ)) (single_mul_pointSum ν ha)
  simp only [HahnSeries.ofPowerSeries_apply_coeff, coeff_rescale] at h
  rw [show (n : ℤ) = ((n : ℤ) - 1) + 1 by ring, HahnSeries.coeff_single_mul_add] at h
  rw [pointCoeff, ← h]
  field_simp

/-- The lowest coefficient. -/
theorem pointCoeff_zero (ν : YoungDiagram) : pointCoeff K ν 0 = 1 := by
  rw [pointCoeff, pointRatio, coeff_zero_eq_constantCoeff_apply, map_mul,
    ← coeff_zero_eq_constantCoeff_apply, coeff_zero_pointSeries, one_mul]
  simp

/-- The second coefficient is zero. -/
theorem pointCoeff_one (ν : YoungDiagram) : pointCoeff K ν 1 = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hs : coeff 1 (sinhSeries (1 : K)) = 0 := by
    have h := congrArg (coeff 1) (rescale_neg_one_sinhSeries (1 : K))
    rw [coeff_rescale, pow_one, neg_one_mul] at h
    exact self_eq_neg.1 h.symm
  have h := congrArg (coeff 1) (mul_invOfUnit (sinhSeries (1 : K)) 1 (by simp))
  rw [coeff_one_mul, hs, constantCoeff_sinhSeries] at h
  rw [pointCoeff, pointRatio, coeff_one_mul, coeff_one_pointSeries]
  simp only [coeff_one, one_ne_zero, if_false, zero_mul, zero_add] at h
  rw [mul_one] at h
  rw [zero_mul, zero_add, h, zero_mul]

/-- Without its pole a power sum at `q^(ν+ρ)` starts with the first power. -/
theorem coeff_pointSum_sub_eq_zero (ν : YoungDiagram) (a : K) {i : ℤ} (hi : i < 1) :
    (pointSum ν a - HahnSeries.single (-1) a⁻¹).coeff i = 0 := by
  obtain rfl | ha := eq_or_ne a 0
  · simp [pointSum, varsigma_zero]
  have hc := coeff_pointSum ν ha
  rw [HahnSeries.coeff_sub]
  rcases lt_trichotomy i (-1) with h | rfl | h
  · have h1 := congrArg (fun f : LaurentSeries K => f.coeff (i + 1)) (single_mul_pointSum ν ha)
    simp only [HahnSeries.coeff_single_mul_add] at h1
    rw [coeff_coe, if_pos (by omega)] at h1
    rw [(mul_eq_zero.1 h1).resolve_left ha, HahnSeries.coeff_single_of_ne h.ne, sub_zero]
  · have := hc 0
    simp [pointCoeff_zero] at this
    simp [this]
  · obtain rfl : i = 0 := by omega
    have := hc 1
    simp [pointCoeff_one] at this
    simp [this]

/-- **The coefficients of a power sum without its pole.** -/
theorem coeff_pointSum_sub (ν : YoungDiagram) (a : K) (n : ℕ) :
    (pointSum ν a - HahnSeries.single (-1) a⁻¹).coeff (n + 1) =
      a ^ (n + 1) * pointCoeff K ν (n + 2) := by
  obtain rfl | ha := eq_or_ne a 0
  · simp [pointSum, varsigma_zero]
  have := coeff_pointSum ν ha (n + 2)
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero,
    show (n : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) - 1 by push_cast; ring, this]
  field_simp
  ring

/-- **Transposition of the diagram** changes the sign of the odd coefficients. -/
theorem pointCoeff_transpose (ν : YoungDiagram) (n : ℕ) :
    pointCoeff K ν.transpose n = (-1) ^ n * pointCoeff K ν n := by
  have hinv : rescale (-1 : K) (invOfUnit (sinhSeries 1) 1) = invOfUnit (sinhSeries 1) 1 := by
    have h1 := congrArg (rescale (-1 : K)) (mul_invOfUnit (sinhSeries (1 : K)) 1 (by simp))
    rw [map_mul, map_one, rescale_neg_one_sinhSeries] at h1
    have h2 := mul_invOfUnit (sinhSeries (1 : K)) 1 (by simp)
    linear_combination (invOfUnit (sinhSeries (1 : K)) 1) * h1 -
      (rescale (-1 : K) (invOfUnit (sinhSeries 1) 1)) * h2
  rw [pointCoeff, pointRatio, pointSeries_transpose, pointCoeff, pointRatio, ← coeff_rescale,
    map_mul (rescale (-1 : K)), hinv]

end GromovWitten.AnyLift
