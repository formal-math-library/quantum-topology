/-
The quantum torus as a representation of the elliptic Hall algebra for general parameters.
-/
import Canon.Lemmas.EllipticHall.QuantumTorus
import Canon.Lemmas.SkeinStructure.Deformation.ExpCoeff

/-!
# The quantum torus represents the elliptic Hall algebra

For `q = r²` and any `t ≠ 0` the rule `u_x ↦ (r^(-d) - r^d)⁻¹ X^x`, `d` the degree of `x` and
`X^x X^y = r^(det x y) X^(x+y)`, respects the relations of `EllipticHall.HallAlgebra q t`.  On the
line of a primitive vector `p` the exponential series of the relations becomes
`(1 - r t⁻¹ z) (1 - r⁻¹ t z) / ((1 - r z) (1 - r⁻¹ z))` at `z = X^p`.

## Main results

* `FurtherTheory.exists_hallRepresentation_of_shifts`: the representation by any family that
  multiplies as the quantum torus does.
-/

noncomputable section

namespace FurtherTheory

open EllipticHall SymmetricFunction

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficients of `(1 - r t⁻¹ z) (1 - r⁻¹ t z) / ((1 - r z) (1 - r⁻¹ z))`. -/
theorem qDiff_mul_completeOfPowerSum_torus (r : Kˣ) {t : K} (ht : t ≠ 0) {d : ℕ} (hd : 0 < d) :
    qDiff r 1 * completeOfPowerSum (fun i => (r : K) ^ i + (r : K)⁻¹ ^ i + -((r : K) * t⁻¹) ^ i +
        -((r : K)⁻¹ * t) ^ i) d =
      ((r : K) + (r : K)⁻¹ - (r : K) * t⁻¹ - (r : K)⁻¹ * t) * qDiff r d := by
  set p : ℕ → K := fun i => (r : K) ^ i + (r : K)⁻¹ ^ i + -((r : K) * t⁻¹) ^ i +
        -((r : K)⁻¹ * t) ^ i with hp
  have hr : (r : K) ≠ 0 := r.ne_zero
  set g := JacobiTrudi.geomSeries (r : K) with hg
  set g' := JacobiTrudi.geomSeries (r : K)⁻¹ with hg'
  have hH : completeSeries p = g * g' * (1 - PowerSeries.C ((r : K) * t⁻¹) * PowerSeries.X) *
        (1 - PowerSeries.C ((r : K)⁻¹ * t) * PowerSeries.X) := by
    rw [hg, hg', ← completeSeries_pow, ← completeSeries_pow, ← completeSeries_neg_pow,
      ← completeSeries_neg_pow, ← completeSeries_add, ← completeSeries_add, ← completeSeries_add]
    rfl
  have h1 : g * (1 - PowerSeries.C (r : K) * PowerSeries.X) = 1 := JacobiTrudi.geomSeries_mul _
  have h2 : g' * (1 - PowerSeries.C (r : K)⁻¹ * PowerSeries.X) = 1 := JacobiTrudi.geomSeries_mul _
  have hti : PowerSeries.C (t : K) * PowerSeries.C (t : K)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  have key : PowerSeries.C ((r : K) - (r : K)⁻¹) * completeSeries p =
      PowerSeries.C ((r : K) - (r : K)⁻¹) +
        PowerSeries.C ((r : K) + (r : K)⁻¹ - (r : K) * t⁻¹ - (r : K)⁻¹ * t) * (g - g') := by
    rw [hH]
    simp only [map_sub, map_add, map_mul]
    generalize PowerSeries.C (r : K) = R at *
    generalize PowerSeries.C (r : K)⁻¹ = R' at *
    generalize PowerSeries.C t = T at *
    generalize PowerSeries.C t⁻¹ = T' at *
    linear_combination (R - R') * (g' * (1 - R' * PowerSeries.X)) * h1 + (R - R') * h2 +
      (R + R' - R * T' - R' * T) * (g * h2 - g' * h1) +
      (R - R') * g * g' * R * R' * PowerSeries.X ^ 2 * hti
  have h := congrArg (PowerSeries.coeff d) key
  rw [PowerSeries.coeff_C_mul, coeff_completeSeries, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C, if_neg hd.ne', zero_add, map_sub] at h
  have hq : ∀ n : ℕ, qDiff r n = (r : K) ^ n - (r : K)⁻¹ ^ n := fun n => by simp [qDiff]
  rw [hq d, show qDiff r 1 = (r : K) - (r : K)⁻¹ by simpa using hq 1, h]
  simp [g, g', JacobiTrudi.geomSeries]

section Shifts

variable {A : Type*} [Ring A] [Algebra K A] (r : Kˣ) {T : ℤ × ℤ → A}
  (hT : ∀ x y, T x * T y = ((r ^ det x y : Kˣ) : K) • T (x + y))

include hT

omit [CharZero K] in
/-- Powers of a shift are shifts. -/
theorem shift_pow (p : ℤ × ℤ) {i : ℕ} (hi : 0 < i) : T p ^ i = T ((i : ℤ) • p) := by
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i _ ih =>
    rw [pow_succ, ih, hT, show det ((i : ℤ) • p) p = 0 by simp [det]; ring, zpow_zero,
      Units.val_one, one_smul, Nat.cast_succ, add_smul, one_smul]

/-- The coefficients of the exponential series on the line of a primitive vector. -/
theorem map_expCoeff_torus (F : FreeAlgebra K Index →ₐ[K] A)
    (hF : ∀ x : Index, F (gen x) = torusScalar r x • T x) (hr : ∀ n : ℕ, 0 < n → qDiff r n ≠ 0)
    {t : K} (ht : t ≠ 0) (p : Index) (hp : deg (p : ℤ × ℤ) = 1) {d : ℕ} (hd : 0 < d) :
    F (expCoeff ((r : K) ^ 2) t p d) =
      completeOfPowerSum (fun i => (r : K) ^ i + (r : K)⁻¹ ^ i + -((r : K) * t⁻¹) ^ i +
        -((r : K)⁻¹ * t) ^ i) d • T ((d : ℤ) • (p : ℤ × ℤ)) := by
  let ψ : FreeAlgebra K Index →ₐ[K] Polynomial K :=
    FreeAlgebra.lift K fun x => Polynomial.C (torusScalar r x) * Polynomial.X ^ deg (x : ℤ × ℤ)
  have hdeg : ∀ i (hi : 0 < i), deg (scale p i hi : ℤ × ℤ) = i := fun i hi => by
    show Int.gcd ((i : ℤ) * _) ((i : ℤ) * _) = i
    rw [Int.gcd_mul_left, Int.natAbs_natCast]
    exact (congrArg (i * ·) hp).trans (mul_one i)
  have hψ : ∀ i (hi : 0 < i), ψ (gen (scale p i hi)) =
      Polynomial.C (qDiff r (-(i : ℤ)))⁻¹ * Polynomial.X ^ i := fun i hi => by
    rw [gen, FreeAlgebra.lift_ι_apply, torusScalar, hdeg]
  have hgen : ∀ i (hi : 0 < i), F (gen (scale p i hi)) =
      Polynomial.aeval (T p) (ψ (gen (scale p i hi))) := fun i hi => by
    rw [hF, hψ, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, shift_pow r hT _ hi,
      ← Algebra.smul_def, torusScalar, hdeg]
    rfl
  have hG : F (expCoeff ((r : K) ^ 2) t p d) =
      Polynomial.aeval (T p) (ψ (expCoeff ((r : K) ^ 2) t p d)) := by
    simp only [expCoeff, map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def, hgen]
  have hr0 : (r : K) ≠ 0 := r.ne_zero
  rw [hG, SkeinStructure.Deformation.algHom_expCoeff _ _ _ ψ _ hψ,
    completeOfPowerSum_congr (p' := fun i => Polynomial.X ^ i * Polynomial.C ((r : K) ^ i +
      (r : K)⁻¹ ^ i + -((r : K) * t⁻¹) ^ i + -((r : K)⁻¹ * t) ^ i)) (fun i hi => ?_) d,
    completeOfPowerSum_scale, ← ringHom_completeOfPowerSum, map_mul, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, shift_pow r hT _ hd, ← Algebra.commutes, ← Algebra.smul_def]
  have hi0 : (i : K) ≠ 0 := by exact_mod_cast hi.ne'
  have e : (i : K) * (alpha ((r : K) ^ 2) t i * (qDiff r (-(i : ℤ)))⁻¹) =
      (r : K) ^ i + (r : K)⁻¹ ^ i + -((r : K) * t⁻¹) ^ i + -((r : K)⁻¹ * t) ^ i := by
    have hΔ : qDiff r (-(i : ℤ)) = (r : K)⁻¹ ^ i - (r : K) ^ i := by simp [qDiff]
    have h0 : (r : K)⁻¹ ^ i - (r : K) ^ i ≠ 0 := by
      rw [← hΔ, qDiff_neg]
      exact neg_ne_zero.2 (hr i hi)
    have h1 : (r : K) ^ i * (r : K)⁻¹ ^ i = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr0, one_pow]
    have h2 : t⁻¹ ^ i * t ^ i = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht, one_pow]
    have h3 : ((r : K) ^ 2) ^ i = (r : K) ^ i * (r : K) ^ i := by rw [← mul_pow, sq]
    have h4 : (((r : K) ^ 2)⁻¹ * t) ^ i = (r : K)⁻¹ ^ i * (r : K)⁻¹ ^ i * t ^ i := by
      rw [mul_pow, ← mul_pow (r : K)⁻¹, ← mul_inv, sq]
    rw [hΔ, alpha, h3, h4, mul_pow, mul_pow, ← mul_assoc, mul_div_cancel₀ _ hi0,
      mul_inv_eq_iff_eq_mul₀ h0]
    generalize (r : K) ^ i = R at *
    generalize (r : K)⁻¹ ^ i = R' at *
    generalize t ^ i = Q at *
    generalize t⁻¹ ^ i = S at *
    linear_combination ((R' - R) * R' * Q * (S - 1) - (1 - S) * (1 - R' * R' * Q)) * h1 +
      (R' - R) * R' * h2
  rw [← e, Polynomial.smul_eq_C_mul, ← Polynomial.C_eq_natCast]
  simp only [map_mul]
  ring

/-- The term of the relations at `q = r²` is that of the specialised algebra. -/
theorem map_hallTerm_torus (F : FreeAlgebra K Index →ₐ[K] A)
    (hF : ∀ x : Index, F (gen x) = torusScalar r x • T x) (hr : ∀ n : ℕ, 0 < n → qDiff r n ≠ 0)
    {t : K} (ht : t ≠ 0) (z : Index) :
    F (hallTerm ((r : K) ^ 2) t z) = F (diagonalTerm r z) := by
  set d := deg (z : ℤ × ℤ) with hd
  have hd0 : 0 < d := deg_pos z.2
  have hr0 : (r : K) ≠ 0 := r.ne_zero
  have h1 : qDiff r 1 = (r : K) - (r : K)⁻¹ := by simp [qDiff]
  have h10 : qDiff r 1 ≠ 0 := by exact_mod_cast hr 1 one_pos
  have hq := qDiff_one_mul_qInt r d
  rw [diagonalTerm, map_smul, hF]
  by_cases hα : alpha ((r : K) ^ 2) t 1 = 0
  · rw [hallTerm_of_eq _ _ hα, map_smul, hF, ← hd]
    refine congrArg (fun c : K => c • torusScalar r z • T z) ?_
    have hd1 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd0.ne'
    have hR : alphaRatio ((r : K) ^ 2) t d = (∑ j ∈ Finset.range d, ((r : K) ^ 2) ^ j) *
        ∑ j ∈ Finset.range d, ((r : K) ^ 2)⁻¹ ^ j := by
      simp only [alpha, pow_one, Nat.cast_one, div_one, mul_eq_zero, sub_eq_zero] at hα
      obtain (h | h) | h := hα
      · refine absurd ?_ h10
        rw [h1]
        field_simp
        rw [← h, sub_self, mul_zero]
      · obtain rfl : t = 1 := by rw [← inv_inv t, ← h, inv_one]
        simp [alphaRatio]
        field_simp
      · obtain rfl : t = (r : K) ^ 2 := by
          rw [← mul_inv_cancel_left₀ (pow_ne_zero 2 hr0) t, ← h, mul_one]
        simp [alphaRatio]
        field_simp
    have hA := mul_neg_geom_sum ((r : K) ^ 2) d
    have hB := mul_neg_geom_sum ((r : K) ^ 2)⁻¹ d
    have hdq : qDiff r (d : ℤ) = (r : K) ^ d - (r : K)⁻¹ ^ d := by simp [qDiff]
    rw [hR]
    refine mul_left_cancel₀ (pow_ne_zero 2 h10) ?_
    rw [← mul_pow, hq, hdq]
    have h5 : (r : K) ^ d * (r : K)⁻¹ ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr0, one_pow]
    have h6 : ((r : K) ^ 2) ^ d = ((r : K) ^ d) ^ 2 := pow_right_comm _ _ _
    have h7 : ((r : K) ^ 2)⁻¹ ^ d = ((r : K)⁻¹ ^ d) ^ 2 := by
      rw [← inv_pow]
      exact pow_right_comm _ _ _
    rw [h6] at hA
    rw [h7] at hB
    have h8 : (r : K) ^ 2 * ((r : K) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hr0)
    have h9 : qDiff r 1 ^ 2 = -((1 - (r : K) ^ 2) * (1 - ((r : K) ^ 2)⁻¹)) := by
      rw [h1]; field_simp; ring
    rw [h9]
    linear_combination (-(1 - ((r : K) ^ 2)⁻¹) * ∑ j ∈ Finset.range d, ((r : K) ^ 2)⁻¹ ^ j) * hA -
      (1 - ((r : K) ^ d) ^ 2) * hB - ((r : K) ^ d * (r : K)⁻¹ ^ d - 1) * h5
  have hp : deg (primitiveIndex z : ℤ × ℤ) = 1 :=
    Int.gcd_div_gcd_div_gcd hd0
  rw [hallTerm_of_ne _ _ hα, map_smul, theta, map_expCoeff_torus r hT F hF hr ht _ hp hd0, ← hd,
    smul_smul, smul_smul]
  have hz : (d : ℤ) • (primitiveIndex z : ℤ × ℤ) = z := deg_zsmul_primitivePart _
  rw [hz]
  refine congrArg (fun c : K => c • T z) ?_
  have hH := qDiff_mul_completeOfPowerSum_torus r ht hd0
  have hα' : alpha ((r : K) ^ 2) t 1 =
      -((r : K) + (r : K)⁻¹ - (r : K) * t⁻¹ - (r : K)⁻¹ * t) * qDiff r 1 := by
    rw [h1, alpha]
    field_simp
    ring
  rw [hα'] at hα ⊢
  rw [torusScalar, qDiff_neg, ← hd]
  have hdq : qDiff r (d : ℤ) ≠ 0 := hr d hd0
  generalize (r : K) + (r : K)⁻¹ - (r : K) * t⁻¹ - (r : K)⁻¹ * t = c at *
  have hc : c ≠ 0 := fun h => hα (by rw [h]; ring)
  generalize completeOfPowerSum (K := K) _ d = H at *
  rw [← hq] at hH hdq ⊢
  generalize QuantumGroup.qInt r (d : ℤ) = Q at *
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hdq
  have hH' : H = c * Q := mul_left_cancel₀ h10 (by rw [hH]; ring)
  rw [hH']
  field_simp

/-- **The quantum torus represents the elliptic Hall algebra.**  If no positive power of `r²` is
`1`, any family with `T_x T_y = r^(det x y) T_(x+y)` gives a representation of the algebra at
`q = r²` and any `t ≠ 0`, by `u_x ↦ (r^(-d) - r^d)⁻¹ T_x`. -/
theorem exists_hallRepresentation_of_shifts (hr : ∀ n : ℕ, 0 < n → qDiff r n ≠ 0) {t : K}
    (ht : t ≠ 0) :
    ∃ φ : HallAlgebra ((r : K) ^ 2) t →ₐ[K] A,
      ∀ x : Index, φ (HallAlgebra.u _ _ x) = torusScalar r x • T x := by
  obtain ⟨φ, hφ⟩ := exists_representation_of_shifts r hr T hT
  set F := φ.comp (RingQuot.mkAlgHom K (IsHallRelation (diagonalTerm r)))
  have hF : ∀ x : Index, F (gen x) = torusScalar r x • T x := hφ
  refine ⟨RingQuot.liftAlgHom K ⟨F, fun a b h => ?_⟩,
    fun x => (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (hF x)⟩
  induction h using IsHallRelation.elim with
  | collinear x y h =>
    exact congrArg φ (RingQuot.mkAlgHom_rel K (IsHallRelation.collinear x y h))
  | triangle x y z hx h hz =>
    rw [map_smul, map_hallTerm_torus r hT F hF hr ht, ← map_smul]
    exact congrArg φ (RingQuot.mkAlgHom_rel K (IsHallRelation.triangle x y z hx h hz))

end Shifts

end FurtherTheory

end
