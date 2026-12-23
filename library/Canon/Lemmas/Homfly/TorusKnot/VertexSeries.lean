/-
The coefficients in the coupling of the series of the vertex operators.
-/
import Canon.Lemmas.Homfly.TorusKnot.QSeries
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The coefficients of `ħ^r`

The coefficient of `ħ^r` of `qSeries a`, as a series in `t`, is `exp (a L)` times a polynomial
`B_r` of degree at most `r` in `u = t / (1 - t)`, where `L = ∑ t^n / n`.  At `a = -j` the
polynomial has degree at most `j`, so its coefficient of `u^p` has the roots `0, -1, …, 1 - p`.
For `r ≥ 1` it vanishes at `a = 0`, and its derivative there is of the form `u (1 + u) γ'`.  The
vertex is a product of two such series.

## Main definitions

* `Homfly.TorusKnot.orderSeries`, `Homfly.TorusKnot.orderPolynomial`

## Main results

* `Homfly.TorusKnot.orderSeries_eq`
* `Homfly.TorusKnot.exists_vertexSeries_structure`
-/

noncomputable section

namespace Homfly.TorusKnot

open PowerSeries SymmetricFunction Finset

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- The series `t / (1 - t)`. -/
def geometricTail : PowerSeries R :=
  PowerSeries.X * PowerSeries.mk 1

omit [Algebra ℚ R] in
theorem geometricTail_eq :
    (geometricTail : PowerSeries R) = PowerSeries.X * (1 + geometricTail) := by
  have h := mk_one_mul_one_sub_eq_one (S := R)
  rw [geometricTail]
  linear_combination PowerSeries.X * h

omit [Algebra ℚ R] in
theorem one_sub_X_mul : (1 - PowerSeries.X : PowerSeries R) * (1 + geometricTail) = 1 := by
  linear_combination geometricTail_eq (R := R)

omit [Algebra ℚ R] in
theorem X_mul_derivative_geometricTail :
    PowerSeries.X * d⁄dX R (geometricTail : PowerSeries R) =
      geometricTail * (1 + geometricTail) := by
  have h := congrArg (d⁄dX R) (one_sub_X_mul (R := R))
  simp only [Derivation.leibniz, map_sub, map_add, Derivation.map_one_eq_zero, smul_eq_mul,
    derivative_X, zero_add, zero_sub] at h
  linear_combination PowerSeries.X * (1 + geometricTail) * h -
    PowerSeries.X * d⁄dX R geometricTail * one_sub_X_mul (R := R) -
    (1 + geometricTail) * geometricTail_eq (R := R)

/-- The polynomial that is `∑_{k ≥ 1} k^i t^k` at `u = t / (1 - t)`. -/
def powerPolynomial : ℕ → Polynomial R
  | 0 => Polynomial.X
  | i + 1 => Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative (powerPolynomial i)

omit [Algebra ℚ R] in
theorem X_mul_derivative_aeval (p : Polynomial R) :
    PowerSeries.X * d⁄dX R (Polynomial.aeval geometricTail p) = Polynomial.aeval geometricTail
      (Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative p) := by
  rw [Derivation.map_aeval, smul_eq_mul]
  simp only [map_mul, map_add, map_one, Polynomial.aeval_X]
  linear_combination Polynomial.aeval geometricTail (Polynomial.derivative p) *
    X_mul_derivative_geometricTail (R := R)

omit [Algebra ℚ R] in
theorem coeff_aeval_powerPolynomial (i n : ℕ) :
    coeff n (Polynomial.aeval (geometricTail : PowerSeries R) (powerPolynomial i : Polynomial R)) =
      if n = 0 then 0 else (n : R) ^ i := by
  induction i with
  | zero => cases n <;> simp [powerPolynomial, geometricTail]
  | succ i ih =>
    rw [powerPolynomial, ← X_mul_derivative_aeval]
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, ih]
      push_cast
      rw [pow_succ]

omit [Algebra ℚ R] in
theorem coeff_zero_powerPolynomial (i : ℕ) : (powerPolynomial i : Polynomial R).coeff 0 = 0 := by
  cases i <;> simp [powerPolynomial, mul_assoc]

omit [Algebra ℚ R] in
theorem natDegree_powerPolynomial (i : ℕ) :
    (powerPolynomial i : Polynomial R).natDegree ≤ i + 1 := by
  induction i with
  | zero => exact Polynomial.natDegree_X_le
  | succ i ih =>
    rw [powerPolynomial]
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (Polynomial.X * (1 + Polynomial.X) : Polynomial R).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add Polynomial.natDegree_X_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)))
    have h2 := Polynomial.natDegree_derivative_le (powerPolynomial i : Polynomial R)
    omega

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem map_powerPolynomial (f : R →+* S) (i : ℕ) :
    (powerPolynomial i).map f = powerPolynomial i := by
  induction i with
  | zero => simp [powerPolynomial]
  | succ i ih => simp [powerPolynomial, Polynomial.derivative_map, ← ih]

/-- The coefficient of `ħ^r` of `qSeries a`, as a series in `t`. -/
def orderSeries (a : R) (r : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => coeff r (qSeries a n)

/-- The polynomial `B_r`. -/
def orderPolynomial (a : R) : ℕ → Polynomial R :=
  completeOfPowerSum fun i =>
    Polynomial.C ((i : R) * coeff i (kernelSeries a)) * powerPolynomial (i - 1)

theorem map_orderPolynomial (f : R →ₐ[ℚ] S) (a : R) (r : ℕ) :
    (orderPolynomial a r).map (f : R →+* S) = orderPolynomial (f a) r := by
  rw [orderPolynomial, ← Polynomial.coe_mapRingHom, ringHom_completeOfPowerSum]
  refine congrArg (completeOfPowerSum · r) (funext fun i => ?_)
  simp [map_powerPolynomial, ← map_kernelSeries f a]

theorem coeff_zero_orderPolynomial (a : R) (r : ℕ) :
    (orderPolynomial a r).coeff 0 = if r = 0 then 1 else 0 := by
  rw [orderPolynomial, ← Polynomial.constantCoeff_apply, ringHom_completeOfPowerSum]
  simp only [Polynomial.constantCoeff_apply, Polynomial.coeff_C_mul, coeff_zero_powerPolynomial,
    mul_zero]
  exact completeOfPowerSum_zero_fun r

theorem natDegree_orderPolynomial (a : R) (r : ℕ) : (orderPolynomial a r).natDegree ≤ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    cases r with
    | zero => simp [orderPolynomial, completeOfPowerSum]
    | succ r =>
      rw [orderPolynomial, completeOfPowerSum, ← orderPolynomial]
      refine (Polynomial.natDegree_smul_le _ _).trans
        (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)
      refine Polynomial.natDegree_mul_le.trans ?_
      have h1 := (Polynomial.natDegree_C_mul_le ((((i : ℕ) + 1 : ℕ) : R) *
        coeff ((i : ℕ) + 1) (kernelSeries a)) _).trans
          (natDegree_powerPolynomial (R := R) ((i : ℕ) + 1 - 1))
      have h2 := ih (r - i) (by omega)
      have := i.2
      omega

theorem orderPolynomial_of_odd (a : R) {r : ℕ} (hr : Odd r) : orderPolynomial a r = 0 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.2 hr.pos
    rw [orderPolynomial, completeOfPowerSum, ← orderPolynomial]
    rw [Finset.sum_eq_zero fun i _ => ?_, smul_zero]
    rcases Nat.even_or_odd ((i : ℕ) + 1) with h | h
    · rw [ih (r - i) (by omega) ?_, mul_zero]
      rw [show r - i = r + 1 - ((i : ℕ) + 1) by omega]
      exact Nat.Odd.sub_even (by omega) hr h
    · rw [coeff_kernelSeries_of_odd a h]
      simp

theorem X_mul_derivative_orderSeries (a : R) (r : ℕ) :
    PowerSeries.X * d⁄dX R (orderSeries a r) = ∑ x ∈ HasAntidiagonal.antidiagonal r,
      PowerSeries.C (coeff x.1 (kernelSeries a)) *
        Polynomial.aeval geometricTail (powerPolynomial x.1 : Polynomial R) *
          orderSeries a x.2 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, map_sum, Finset.sum_eq_zero fun x _ => ?_]
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
      ← coeff_zero_eq_constantCoeff_apply (φ := Polynomial.aeval _ _),
      coeff_aeval_powerPolynomial, if_pos rfl, mul_zero, zero_mul]
  | succ n =>
    have hR : ∀ x : ℕ × ℕ, coeff (n + 1) (PowerSeries.C (coeff x.1 (kernelSeries a)) *
        Polynomial.aeval geometricTail (powerPolynomial x.1 : Polynomial R) *
          orderSeries a x.2) = ∑ i ∈ Finset.range (n + 1),
            coeff x.1 (qRatio a (i + 1)) * coeff x.2 (qSeries a (n - i)) := by
      intro x
      rw [mul_assoc, coeff_C_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
        coeff i (Polynomial.aeval geometricTail (powerPolynomial x.1 : Polynomial R)) *
          coeff j (orderSeries a x.2), Finset.sum_range_succ', mul_add, Finset.mul_sum]
      simp only [coeff_aeval_powerPolynomial, orderSeries, coeff_mk, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, if_false, if_true, zero_mul, mul_zero, add_zero, qRatio,
        coeff_rescale, Nat.succ_sub_succ]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h := congrArg (coeff r) (succ_mul_completeOfPowerSum (qRatio a) n)
    rw [← qSeries, show ((n : PowerSeries R) + 1) = PowerSeries.C ((n : R) + 1) by simp,
      coeff_C_mul, map_sum] at h
    rw [coeff_succ_X_mul, coeff_derivative, orderSeries, coeff_mk, mul_comm, h, map_sum,
      Finset.sum_congr rfl fun x _ => hR x, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => coeff_mul r _ _

/-- **The coefficient of `ħ^r`.** -/
theorem orderSeries_eq (a : R) (r : ℕ) :
    orderSeries a r =
      completeSeries (fun _ => a) * Polynomial.aeval geometricTail (orderPolynomial a r) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    let D : Derivation ℚ (Polynomial R) (Polynomial R) :=
      ((Polynomial.X * (1 + Polynomial.X) : Polynomial R) •
        Polynomial.derivative').restrictScalars ℚ
    set E := completeSeries fun _ : ℕ => a
    set u : PowerSeries R := geometricTail
    set Q : ℕ → PowerSeries R := fun i =>
      PowerSeries.C (coeff i (kernelSeries a)) *
        Polynomial.aeval u (powerPolynomial i : Polynomial R) with hQ
    have hP : PowerSeries.X * powerSumSeries (fun _ : ℕ => a) = Q 0 := by
      simp only [hQ, powerPolynomial, Polynomial.aeval_X, u, geometricTail,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_kernelSeries]
      rw [show powerSumSeries (fun _ : ℕ => a) = PowerSeries.C a * PowerSeries.mk 1 by
        ext m; simp [powerSumSeries]]
      ring
    have hterm : ∀ i : ℕ, Polynomial.aeval u ((i : ℚ)⁻¹ •
        D (Polynomial.C ((i : R) * coeff i (kernelSeries a)) * powerPolynomial (i - 1))) =
          if i = 0 then 0 else Q i := by
      intro i
      cases i with
      | zero => simp
      | succ i =>
        rw [if_neg i.succ_ne_zero, Derivation.leibniz,
          show D (Polynomial.C _) = 0 by simp [D], smul_zero, add_zero, smul_eq_mul,
          Nat.add_sub_cancel, show D (powerPolynomial i) = powerPolynomial (i + 1) by
            simp [D, powerPolynomial], map_mul, ← map_natCast (algebraMap ℚ R),
          Algebra.smul_def (R := ℚ) (A := Polynomial R),
          IsScalarTower.algebraMap_apply ℚ R (Polynomial R), Polynomial.algebraMap_eq]
        simp only [map_mul, Polynomial.aeval_C, hQ]
        rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul (algebraMap ℚ R),
          inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℚ)).2 i.succ_ne_zero), map_one, map_one,
          one_mul]
        rfl
    have hB : PowerSeries.X * d⁄dX R (E * Polynomial.aeval u (orderPolynomial a r)) =
        Q 0 * (E * Polynomial.aeval u (orderPolynomial a r)) +
          ∑ x ∈ HasAntidiagonal.antidiagonal r,
            (if x.1 = 0 then 0 else Q x.1) * (E * Polynomial.aeval u (orderPolynomial a x.2)) := by
      have hd := congrArg (Polynomial.aeval u)
        (derivation_completeOfPowerSum D (fun i => Polynomial.C ((i : R) *
          coeff i (kernelSeries a)) * powerPolynomial (i - 1)) r)
      simp only [map_sum, map_mul (Polynomial.aeval u), hterm] at hd
      rw [show ∀ p, D p = Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative p from
        fun p => rfl, ← X_mul_derivative_aeval] at hd
      have hsum : ∑ x ∈ HasAntidiagonal.antidiagonal r,
          (if x.1 = 0 then 0 else Q x.1) * (E * Polynomial.aeval u (orderPolynomial a x.2)) =
            E * (PowerSeries.X * d⁄dX R (Polynomial.aeval u (orderPolynomial a r))) := by
        rw [orderPolynomial, hd, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hsum, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_completeSeries, ← hP]
      ring
    set Z := orderSeries a r - E * Polynomial.aeval u (orderPolynomial a r) with hZ
    have hθ : PowerSeries.X * d⁄dX R Z = PowerSeries.X * (powerSumSeries (fun _ => a) * Z) := by
      rw [← mul_assoc, hP, hZ, map_sub, mul_sub, hB, X_mul_derivative_orderSeries]
      have hmem : ((0, r) : ℕ × ℕ) ∈ HasAntidiagonal.antidiagonal r := by simp
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
      simp only [if_true, zero_mul, zero_add]
      have hrest : ∀ x ∈ (HasAntidiagonal.antidiagonal r).erase (0, r),
          (if x.1 = 0 then 0 else Q x.1) * (E * Polynomial.aeval u (orderPolynomial a x.2)) =
            Q x.1 * orderSeries a x.2 := by
        intro x hx
        obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
        rw [HasAntidiagonal.mem_antidiagonal] at hx
        have h1 : x.1 ≠ 0 := fun h => hne (Prod.ext h (by omega))
        rw [if_neg h1, ih x.2 (by omega)]
      rw [Finset.sum_congr rfl hrest]
      simp only [hQ]
      ring
    have h0 : constantCoeff Z = 0 := by
      have hu : ∀ p : Polynomial R, constantCoeff (Polynomial.aeval u p) = p.coeff 0 := fun p => by
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [hp, hq]
        | monomial m b => cases m <;> simp [Polynomial.aeval_monomial, u, geometricTail]
      rw [hZ, map_sub, map_mul, constantCoeff_completeSeries, one_mul, hu,
        coeff_zero_orderPolynomial, ← coeff_zero_eq_constantCoeff_apply, orderSeries, coeff_mk,
        qSeries, completeOfPowerSum, coeff_one, sub_self]
    rw [← sub_eq_zero, ← hZ, eq_C_mul_completeSeries (PowerSeries.X_mul_cancel hθ), h0, map_zero,
      zero_mul]

/-- The kernel at a number with square zero. -/
theorem kernelSeries_of_mul_self_eq_zero {a : R} (ha : a * a = 0) :
    kernelSeries a =
      PowerSeries.C a * PowerSeries.map (algebraMap ℚ R) (sinhSeries (1 : ℚ))⁻¹ := by
  rw [kernelSeries]
  congr 1
  ext n
  cases n with
  | zero => simp [constantCoeff_sinhSeries]
  | succ n => simp [sinhSeries, pow_succ, mul_assoc, ha]

/-- At a number with square zero `B_r` is linear in it. -/
theorem orderPolynomial_of_mul_self_eq_zero {a : R} (ha : a * a = 0) (i : ℕ) :
    orderPolynomial a (i + 1) = Polynomial.C (a * algebraMap ℚ R
      (coeff (i + 1) (sinhSeries (1 : ℚ))⁻¹)) * powerPolynomial i := by
  rw [orderPolynomial]
  set p := fun i : ℕ => Polynomial.C ((i : R) * coeff i (kernelSeries a)) * powerPolynomial (i - 1)
    with hp
  have hpp : ∀ i j, p i * p j = 0 := fun i j => by
    simp only [hp, kernelSeries_of_mul_self_eq_zero ha, coeff_C_mul]
    rw [mul_mul_mul_comm, ← map_mul, mul_mul_mul_comm (i : R), mul_mul_mul_comm a, ha]
    simp
  have key : ∀ n, completeOfPowerSum p (n + 1) = ((n : ℚ) + 1)⁻¹ • p (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [completeOfPowerSum, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ => ?_]
      · simp [completeOfPowerSum]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2
          (show 0 < n - (j.castSucc : ℕ) by simp)
        rw [hm, ih m (by omega), mul_smul_comm, hpp, smul_zero]
  rw [key, hp]
  simp only [Nat.add_sub_cancel, kernelSeries_of_mul_self_eq_zero ha, coeff_C_mul, coeff_map,
    Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ R (Polynomial R), Polynomial.algebraMap_eq]
  rw [← mul_assoc, ← map_mul]
  congr 2
  rw [← map_natCast (algebraMap ℚ R), ← mul_assoc, ← map_mul, Nat.cast_add_one,
    inv_mul_cancel₀ (Nat.cast_add_one_ne_zero i), map_one, one_mul]

omit [Algebra ℚ R] in
theorem eq_zero_of_aeval_geometricTail {p : Polynomial R}
    (h : Polynomial.aeval (geometricTail : PowerSeries R) p = 0) : p = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h' := congrArg (coeff n) h
    rw [Polynomial.aeval_eq_sum_range' (n := p.natDegree + n + 1) (by omega), map_sum,
      Finset.sum_eq_single n, map_zero] at h'
    · simpa [geometricTail, mul_pow, coeff_X_pow_mul'] using h'
    · intro m _ hm
      rcases Nat.lt_or_gt_of_ne hm with hlt | hgt
      · rw [ih m hlt]; simp
      · simp [geometricTail, mul_pow, coeff_X_pow_mul', Nat.not_le.2 hgt]
    · intro hn
      simp at hn

theorem completeSeries_neg_natCast (j : ℕ) :
    completeSeries (fun _ => -(j : R)) = (1 - PowerSeries.X) ^ j := by
  induction j with
  | zero =>
    refine Eq.trans ?_ (pow_zero _).symm
    refine (eq_completeSeries (by simp) ?_).symm
    ext m
    simp [powerSumSeries]
  | succ j ih =>
    rw [pow_succ, ← ih, show (1 - PowerSeries.X : PowerSeries R) = 1 - PowerSeries.C 1 *
      PowerSeries.X by simp, ← completeSeries_neg_pow, ← completeSeries_add]
    congr 1
    funext k
    simp
    ring

/-- At `a = -j` the degree of `B_r` is at most `j`. -/
theorem coeff_orderPolynomial_neg_natCast (j r : ℕ) {p : ℕ} (hp : j < p) :
    (orderPolynomial (-(j : R)) r).coeff p = 0 := by
  set A := orderSeries (-(j : R)) r with hA
  set W : Polynomial R := ∑ i ∈ Finset.range (j + 1),
    Polynomial.C (coeff i A) * Polynomial.X ^ i * (1 + Polynomial.X) ^ (j - i) with hW
  suffices h : orderPolynomial (-(j : R)) r = W by
    rw [h, hW, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    rw [Finset.mem_range] at hi
    refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le i))
      (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (j - i)
        ((Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp) Polynomial.natDegree_X_le)))))) ?_
    omega
  refine sub_eq_zero.1 (eq_zero_of_aeval_geometricTail ?_)
  rw [map_sub, sub_eq_zero]
  set u : PowerSeries R := geometricTail
  have hfin : A = ∑ i ∈ Finset.range (j + 1), PowerSeries.C (coeff i A) * PowerSeries.X ^ i := by
    ext n
    rw [map_sum]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [hA, orderSeries, coeff_mk, qSeries_neg_natCast j (by omega), map_zero]
  have heq := orderSeries_eq (-(j : R)) r
  rw [completeSeries_neg_natCast, ← hA] at heq
  calc Polynomial.aeval u (orderPolynomial (-(j : R)) r)
      = (1 + u) ^ j * A := by
        rw [heq, ← mul_assoc, ← mul_pow, mul_comm (1 + u), one_sub_X_mul, one_pow, one_mul]
    _ = Polynomial.aeval u W := by
        conv_lhs => rw [hfin]
        rw [hW, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [map_mul, map_pow, map_add, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
        rw [Finset.mem_range] at hi
        rw [show u ^ i = PowerSeries.X ^ i * (1 + u) ^ i by
            rw [← mul_pow, ← show u = PowerSeries.X * (1 + u) from geometricTail_eq],
          show (1 + u) ^ j = (1 + u) ^ i * (1 + u) ^ (j - i) by rw [← pow_add]; congr 1; omega,
          show algebraMap R (PowerSeries R) (coeff i A) = PowerSeries.C (coeff i A) from rfl]
        ring

/-- The coefficient of `u^p` of `B_r` as a polynomial in `a` is divisible by
`a (a + 1) ⋯ (a + p - 1)`. -/
theorem prod_dvd_coeff_orderPolynomial (r p : ℕ) :
    (∏ i ∈ Finset.range p, (Polynomial.X + Polynomial.C (i : ℂ))) ∣
      (orderPolynomial (Polynomial.X : Polynomial ℂ) r).coeff p := by
  refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun i hi => ?_
  · have h := Polynomial.pairwise_coprime_X_sub_C (K := ℂ) (s := fun n : ℕ => -(n : ℂ))
      (neg_injective.comp Nat.cast_injective) hij
    simpa [Function.onFun] using h
  · rw [← sub_neg_eq_add, ← map_neg, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have h := map_orderPolynomial ((Polynomial.aeval (-(i : ℂ))).restrictScalars ℚ)
      (Polynomial.X : Polynomial ℂ) r
    simp only [AlgHom.restrictScalars_apply, Polynomial.aeval_X] at h
    have h' := congrArg (fun q => Polynomial.coeff q p) h
    rw [Polynomial.coeff_map, coeff_orderPolynomial_neg_natCast i r (Finset.mem_range.1 hi)] at h'
    simpa using h'

omit [Algebra ℚ R] in
theorem rescale_aeval (c : R) (F : PowerSeries R) (p : Polynomial R) :
    rescale c (Polynomial.aeval F p) = Polynomial.aeval (rescale c F) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m b =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1
    ext n
    cases n <;> simp [coeff_rescale, coeff_C]

/-- The coefficient of `ħ^r` of the vertex. -/
theorem coeff_vertexSeries (c a : R) (r n : ℕ) :
    coeff r (vertexSeries c a n) = coeff n (completeSeries (fun k => a * (c ^ k - 1)) *
      ∑ x ∈ HasAntidiagonal.antidiagonal r,
        Polynomial.aeval (rescale c geometricTail) (orderPolynomial a x.1) *
          Polynomial.aeval geometricTail (orderPolynomial (-a) x.2)) := by
  have hE : completeSeries (fun k => a * (c ^ k - 1)) =
      rescale c (completeSeries fun _ => a) * completeSeries (fun _ => -a) := by
    rw [show (fun k => a * (c ^ k - 1)) = (fun k => c ^ k * a) + (fun _ : ℕ => -a) by
      funext k; simp only [Pi.add_apply]; ring, completeSeries_add]
    congr 1
    ext m
    rw [coeff_rescale, coeff_completeSeries, coeff_completeSeries, completeOfPowerSum_scale]
  have hx : ∀ x : ℕ × ℕ, coeff n (rescale c (completeSeries fun _ => a) *
      completeSeries (fun _ => -a) *
        (Polynomial.aeval (rescale c geometricTail) (orderPolynomial a x.1) *
          Polynomial.aeval geometricTail (orderPolynomial (-a) x.2))) =
      ∑ y ∈ HasAntidiagonal.antidiagonal n,
        c ^ y.1 * (coeff x.1 (qSeries a y.1) * coeff x.2 (qSeries (-a) y.2)) := by
    intro x
    rw [mul_mul_mul_comm (rescale c _), ← rescale_aeval, ← map_mul, ← orderSeries_eq,
      ← orderSeries_eq, coeff_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [coeff_rescale, orderSeries, orderSeries, coeff_mk, coeff_mk]
    ring
  rw [hE, Finset.mul_sum, map_sum, vertexSeries, map_sum, Finset.sum_congr rfl fun x _ => hx x,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_mul, Finset.mul_sum]

/-- The product `∏_{i < p} (X + i) · ∏_{i < q} (X - i)`. -/
def vertexFactor (p q : ℕ) : Polynomial ℂ :=
  (∏ i ∈ Finset.range p, (Polynomial.X + Polynomial.C (i : ℂ))) *
    ∏ i ∈ Finset.range q, (Polynomial.X - Polynomial.C (i : ℂ))

/-- **The coefficients of the vertex.**  With `u = t / (1 - t)` and `u_c` its value at `c t`, the
coefficient of `ħ^r` of the vertex is `exp (∑ a (c^k - 1) t^k / k)` times a combination of
`u_c^p u^q` whose coefficients are polynomials in `a` divisible by `vertexFactor p q`.  For
`r ≥ 1` they vanish at `a = 0`, and their derivatives there combine to the difference of one
polynomial `u (1 + u) γ'` of degree at most `r` at `u_c` and at `u`. -/
theorem exists_vertexSeries_structure (r : ℕ) : ∃ β : ℕ → ℕ → Polynomial ℂ,
    (Odd r → β = 0) ∧
    (∀ (c a : ℂ) (n : ℕ), coeff r (vertexSeries c a n) =
      coeff n (completeSeries (fun k => a * (c ^ k - 1)) *
        ∑ p ∈ Finset.range (r + 1), ∑ q ∈ Finset.range (r + 1),
          PowerSeries.C ((vertexFactor p q * β p q).eval a) *
            rescale c geometricTail ^ p * geometricTail ^ q)) ∧
    (0 < r → (∀ p q, (vertexFactor p q * β p q).eval 0 = 0) ∧
      ∃ γ : Polynomial ℂ,
        (Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative γ).natDegree ≤ r ∧ ∀ p q,
        (Polynomial.derivative (vertexFactor p q * β p q)).eval 0 =
          (if q = 0 then (Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative γ).coeff p
            else 0) -
          (if p = 0 then (Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative γ).coeff q
            else 0)) := by
  set B := fun s => orderPolynomial (Polynomial.X : Polynomial ℂ) s with hBdef
  choose β₀ hβ₀ using fun s p => prod_dvd_coeff_orderPolynomial s p
  refine ⟨fun p q => ∑ x ∈ HasAntidiagonal.antidiagonal r,
    β₀ x.1 p * ((-1) ^ q * (β₀ x.2 q).comp (-Polynomial.X)), ?_, ?_, ?_⟩
  · intro hr
    funext p q
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    have h0 : ∀ s m, Odd s → β₀ s m = 0 := fun s m hs => by
      have h := hβ₀ s m
      rw [orderPolynomial_of_odd _ hs, Polynomial.coeff_zero] at h
      refine (mul_eq_zero.1 h.symm).resolve_left ?_
      exact Finset.prod_ne_zero_iff.2 fun i _ => (Polynomial.monic_X_add_C _).ne_zero
    rcases Nat.even_or_odd x.1 with h | h
    · rw [h0 x.2 q (by
        rw [← hx, Nat.odd_add] at hr
        exact Nat.not_even_iff_odd.1 fun he => Nat.not_odd_iff_even.2 h (hr.2 he))]
      simp
    · rw [h0 x.1 p h]
      simp
  all_goals
    have hfull : ∀ p q, vertexFactor p q * (∑ x ∈ HasAntidiagonal.antidiagonal r,
        β₀ x.1 p * ((-1) ^ q * (β₀ x.2 q).comp (-Polynomial.X))) =
          ∑ x ∈ HasAntidiagonal.antidiagonal r,
            (B x.1).coeff p * ((B x.2).coeff q).comp (-Polynomial.X) := fun p q => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hBdef, hβ₀, Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp, vertexFactor]
      have h : ∏ i ∈ Finset.range q, (-Polynomial.X + Polynomial.C (i : ℂ)) =
          (-1) ^ q * ∏ i ∈ Finset.range q, (Polynomial.X - Polynomial.C (i : ℂ)) := by
        rw [Finset.prod_congr (rfl : Finset.range q = _) fun (i : ℕ) _ =>
          show -Polynomial.X + Polynomial.C (i : ℂ) =
          -1 * (Polynomial.X - Polynomial.C (i : ℂ)) by ring, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_range]
      rw [h]
      ring
  · intro c a n
    rw [coeff_vertexSeries]
    congr 2
    have hev : ∀ (s m : ℕ) (b : ℂ), (orderPolynomial b s).coeff m = ((B s).coeff m).eval b := by
      intro s m b
      have h := map_orderPolynomial ((Polynomial.aeval b).restrictScalars ℚ)
        (Polynomial.X : Polynomial ℂ) s
      simp only [AlgHom.restrictScalars_apply, Polynomial.aeval_X] at h
      rw [← h, Polynomial.coeff_map]
      simp [hBdef]
    simp only [hfull, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_neg, Polynomial.eval_X, ← hev, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun p (_ : p ∈ Finset.range (r + 1)) => Finset.sum_comm,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rw [Polynomial.aeval_eq_sum_range' (n := r + 1)
        (by have := natDegree_orderPolynomial a x.1; omega),
      Polynomial.aeval_eq_sum_range' (n := r + 1)
        (by have := natDegree_orderPolynomial (-a) x.2; omega), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    ring
  · intro hr
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 hr
    set d : ℂ := algebraMap ℚ ℂ (coeff (i + 1) (sinhSeries (1 : ℚ))⁻¹) with hd
    have hone : ∀ m, (B 0).coeff m = if m = 0 then 1 else 0 := fun m => by
      simp [hBdef, orderPolynomial, completeOfPowerSum, Polynomial.coeff_one]
    have hdual : ∀ s m, ((B (s + 1)).coeff m).eval 0 = 0 ∧
        (Polynomial.derivative ((B (s + 1)).coeff m)).eval 0 =
          algebraMap ℚ ℂ (coeff (s + 1) (sinhSeries (1 : ℚ))⁻¹) *
            (powerPolynomial s : Polynomial ℂ).coeff m := by
      intro s m
      have hf : ∀ b : Polynomial ℂ, TrivSqZeroExt.fst (Polynomial.aeval DualNumber.eps b) =
          b.eval 0 ∧ TrivSqZeroExt.snd (Polynomial.aeval DualNumber.eps b) =
            (Polynomial.derivative b).eval 0 := fun b => by
        induction b using Polynomial.induction_on' with
        | add p q hp hq => simp [hp, hq]
        | monomial k e =>
          match k with
          | 0 => simp [TrivSqZeroExt.algebraMap_eq_inl]
          | 1 => simp [TrivSqZeroExt.algebraMap_eq_inl]
          | k + 2 => simp [pow_succ, mul_assoc, DualNumber.eps_mul_eps]
      have h := map_orderPolynomial
        ((Polynomial.aeval (DualNumber.eps : DualNumber ℂ)).restrictScalars ℚ)
        (Polynomial.X : Polynomial ℂ) (s + 1)
      simp only [AlgHom.restrictScalars_apply, Polynomial.aeval_X] at h
      rw [orderPolynomial_of_mul_self_eq_zero (DualNumber.eps_mul_eps (R := ℂ)) s,
        ← map_powerPolynomial (algebraMap ℂ (DualNumber ℂ)) s] at h
      have h' := congrArg (fun q => Polynomial.coeff q m) h
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at h'
      have hc := hf ((B (s + 1)).coeff m)
      simp only [hBdef] at hc ⊢
      rw [← hc.1, ← hc.2]
      simp only [RingHom.coe_coe, AlgHom.coe_restrictScalars'] at h'
      rw [h', IsScalarTower.algebraMap_apply ℚ ℂ (DualNumber ℂ)]
      simp [TrivSqZeroExt.algebraMap_eq_inl]
    have h0 : ∀ s m, 0 < s → ((B s).coeff m).eval 0 = 0 := fun s m hs => by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one.2 hs
      exact (hdual s m).1
    have hγ : ∀ m, (Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative
        (Polynomial.C d * powerPolynomial (i - 1))).coeff m =
          d * (powerPolynomial i : Polynomial ℂ).coeff m := by
      intro m
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have : d = 0 := by
          have h := coeff_kernelSeries_of_odd (1 : ℚ) (n := 1) odd_one
          have h1 : constantCoeff (sinhSeries (1 : ℚ))⁻¹ = 1 := by
            simp [constantCoeff_sinhSeries]
          rw [kernelSeries, coeff_mul, Nat.sum_antidiagonal_succ] at h
          simp [constantCoeff_sinhSeries, h1, coeff_sinhSeries_of_odd] at h
          simp [hd, h]
        simp [this]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hi
        rw [Polynomial.derivative_C_mul, mul_left_comm, Polynomial.coeff_C_mul,
          Nat.add_sub_cancel]
        rfl
    have hdeg : (Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative
        (Polynomial.C d * powerPolynomial (i - 1))).natDegree ≤ i + 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm => by
        rw [hγ, Polynomial.coeff_eq_zero_of_natDegree_lt
          ((natDegree_powerPolynomial (R := ℂ) i).trans_lt hm), mul_zero]
    refine ⟨fun p q => ?_, Polynomial.C d * powerPolynomial (i - 1), hdeg, fun p q => ?_⟩
    · rw [hfull, Polynomial.eval_finsetSum]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      rcases Nat.eq_zero_or_pos x.1 with h | h
      · simp [Polynomial.eval_comp, h0 x.2 q (by omega)]
      · simp [h0 x.1 p h]
    · rw [hfull, map_sum, Polynomial.eval_finsetSum,
        Finset.sum_eq_add (i + 1, 0) (0, i + 1) (by simp)]
      · simp only [hγ]
        simp only [Polynomial.derivative_mul, Polynomial.derivative_comp, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
          neg_zero, hone, (hdual i _).1, (hdual i _).2]
        split_ifs <;> simp [hd, sub_eq_add_neg]
      · intro x hx hne
        rw [HasAntidiagonal.mem_antidiagonal] at hx
        have h1 : 0 < x.1 ∧ 0 < x.2 := by
          rcases x with ⟨_ | x₁, _ | x₂⟩ <;> simp_all
        simp [Polynomial.eval_comp, h0 x.1 p h1.1, h0 x.2 q h1.2]
      · simp
      · simp

end Homfly.TorusKnot
