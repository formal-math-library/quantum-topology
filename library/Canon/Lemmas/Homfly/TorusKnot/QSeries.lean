/-
The series `exp (∑ ς(k a) t^k / (k ς(k)))`.
-/
import Canon.Lemmas.Homfly.TorusKnot.FramedProduct
import Canon.Lemmas.SymmetricFunction.CompleteSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The series of the vertex operators

`ς(k a) / ς(k)` is a power series in the coupling, `rescale k` of the even series
`kernelSeries a = sinh (a ħ / 2) / sinh (ħ / 2)`.  The coefficients of `qSeries a`, the series
`exp (∑ ς(k a) t^k / (k ς(k)))`, are power series in the coupling, and at `a = -j` it is the
polynomial `∏_{i < j} (1 - t q^((j-1)/2 - i))` of degree `j`.

## Main definitions

* `Homfly.TorusKnot.kernelSeries`, `Homfly.TorusKnot.qRatio`, `Homfly.TorusKnot.qSeries`
* `Homfly.TorusKnot.vertexSeries`: the coefficients of `y^n` of the evaluated vertex, times `l^n`.

## Main results

* `Homfly.TorusKnot.qSeries_neg_natCast`: the polynomial case.
* `Homfly.TorusKnot.evalScaled_vertexCoeff`: the evaluated vertex.
-/

noncomputable section

namespace Homfly.TorusKnot

open PowerSeries SymmetricFunction

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- The series `(q^(a/2) - q^(-a/2)) / ħ` in `ħ`. -/
def sinhSeries (a : R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    ((1 - (-1) ^ (n + 1)) * 2⁻¹ ^ (n + 1) / (n + 1).factorial : ℚ) • a ^ (n + 1)

theorem X_mul_sinhSeries (a : R) :
    X * sinhSeries a = rescale ((2⁻¹ : ℚ) • a) (exp R) - rescale (-((2⁻¹ : ℚ) • a)) (exp R) := by
  ext n
  cases n with
  | zero =>
    rw [map_sub, coeff_rescale, coeff_rescale, coeff_zero_X_mul, pow_zero, pow_zero, sub_self]
  | succ n =>
    simp only [coeff_succ_X_mul, sinhSeries, coeff_mk, map_sub, coeff_rescale, coeff_exp,
      Algebra.smul_def, mul_pow, neg_pow (algebraMap ℚ R 2⁻¹ * a), div_eq_mul_inv, one_mul,
      map_mul, map_pow, map_neg, map_one]
    ring

theorem varsigma_eq (a : R) :
    varsigma a = HahnSeries.ofPowerSeries ℤ R (X * sinhSeries a) := by
  rw [X_mul_sinhSeries, map_sub]
  rfl

theorem constantCoeff_sinhSeries (a : R) : constantCoeff (sinhSeries a) = a := by
  rw [← coeff_zero_eq_constantCoeff_apply, sinhSeries, coeff_mk]
  norm_num

theorem sinhSeries_mul (k a : R) : sinhSeries (k * a) = C k * rescale k (sinhSeries a) := by
  ext n
  simp only [sinhSeries, coeff_mk, coeff_C_mul, coeff_rescale, mul_pow, pow_succ,
    Algebra.smul_def]
  ring

theorem map_sinhSeries (f : R →ₐ[ℚ] S) (a : R) :
    PowerSeries.map (f : R →+* S) (sinhSeries a) = sinhSeries (f a) := by
  ext n
  simp [sinhSeries]

/-- The coefficients of odd degree vanish. -/
theorem coeff_sinhSeries_of_odd (a : R) {n : ℕ} (hn : Odd n) : coeff n (sinhSeries a) = 0 := by
  rw [sinhSeries, coeff_mk, Even.neg_one_pow (Odd.add_one hn)]
  simp

theorem rescale_neg_one_sinhSeries (a : R) : rescale (-1) (sinhSeries a) = sinhSeries a := by
  ext n
  rw [coeff_rescale]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, one_mul]
  · rw [coeff_sinhSeries_of_odd a h, mul_zero]

theorem sinhSeries_neg (a : R) : sinhSeries (-a) = -sinhSeries a := by
  rw [← neg_one_mul a, sinhSeries_mul, rescale_neg_one_sinhSeries, map_neg, map_one, neg_one_mul]

/-- The series `sinh (a ħ / 2) / sinh (ħ / 2)`. -/
def kernelSeries (a : R) : PowerSeries R :=
  sinhSeries a * PowerSeries.map (algebraMap ℚ R) (sinhSeries (1 : ℚ))⁻¹

theorem sinhSeries_one_ne : constantCoeff (sinhSeries (1 : ℚ)) ≠ 0 := by
  rw [constantCoeff_sinhSeries]
  exact one_ne_zero

theorem kernelSeries_mul (a : R) : kernelSeries a * sinhSeries 1 = sinhSeries a := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ R))
    (PowerSeries.inv_mul_cancel _ sinhSeries_one_ne)
  have h1 := map_sinhSeries (Algebra.ofId ℚ R) 1
  rw [map_one] at h1
  rw [map_mul, map_one, show (algebraMap ℚ R : ℚ →+* R) = (Algebra.ofId ℚ R : ℚ →+* R) from rfl,
    h1] at h
  rw [kernelSeries, mul_assoc]
  exact (congrArg (sinhSeries a * ·) h).trans (mul_one _)

theorem constantCoeff_kernelSeries (a : R) : constantCoeff (kernelSeries a) = a := by
  simpa [constantCoeff_sinhSeries] using congrArg constantCoeff (kernelSeries_mul a)

theorem map_kernelSeries (f : R →ₐ[ℚ] S) (a : R) :
    PowerSeries.map (f : R →+* S) (kernelSeries a) = kernelSeries (f a) := by
  rw [kernelSeries, kernelSeries, map_mul, map_sinhSeries]
  congr 1
  ext n
  simp

theorem kernelSeries_neg (a : R) : kernelSeries (-a) = -kernelSeries a := by
  rw [kernelSeries, sinhSeries_neg, neg_mul]
  rfl

/-- The kernel is an even series. -/
theorem coeff_kernelSeries_of_odd (a : R) {n : ℕ} (hn : Odd n) :
    coeff n (kernelSeries a) = 0 := by
  have hu : IsUnit (sinhSeries (1 : R)) :=
    isUnit_iff_constantCoeff.2 (by rw [constantCoeff_sinhSeries]; exact isUnit_one)
  have h : rescale (-1) (kernelSeries a) = kernelSeries a := by
    refine hu.mul_right_cancel ?_
    rw [kernelSeries_mul]
    conv_lhs => rw [← rescale_neg_one_sinhSeries (1 : R)]
    rw [← map_mul, kernelSeries_mul, rescale_neg_one_sinhSeries]
  have h' := congrArg (coeff n) h
  rw [coeff_rescale, hn.neg_one_pow, neg_one_mul, neg_eq_iff_add_eq_zero, ← two_mul] at h'
  exact eq_zero_of_natCast_mul (n := 2) two_ne_zero (by exact_mod_cast h')

/-- The series `ς(k a) / ς(k)`. -/
def qRatio (a : R) (k : ℕ) : PowerSeries R :=
  rescale (k : R) (kernelSeries a)

theorem qRatio_mul_sinhSeries (a : R) (k : ℕ) :
    qRatio a k * sinhSeries (k : R) = sinhSeries ((k : R) * a) := by
  rw [← mul_one (k : R), sinhSeries_mul, mul_one, sinhSeries_mul, qRatio, ← kernelSeries_mul a,
    map_mul]
  ring

theorem map_qRatio (f : R →ₐ[ℚ] S) (a : R) (k : ℕ) :
    PowerSeries.map (f : R →+* S) (qRatio a k) = qRatio (f a) k := by
  ext n
  simp [qRatio, coeff_rescale, ← map_kernelSeries f a]

theorem qRatio_neg (a : R) (k : ℕ) : qRatio (-a) k = -qRatio a k := by
  rw [qRatio, qRatio, kernelSeries_neg, map_neg]

/-- The series `exp (∑ t^k ς(k a) / (k ς(k)))`, by its coefficients. -/
def qSeries (a : R) : ℕ → PowerSeries R :=
  completeOfPowerSum (qRatio a)

theorem map_qSeries (f : R →ₐ[ℚ] S) (a : R) (n : ℕ) :
    PowerSeries.map (f : R →+* S) (qSeries a n) = qSeries (f a) n := by
  rw [qSeries, qSeries]
  refine (map_completeOfPowerSum (PowerSeries.mapAlgHom f) _ n).trans ?_
  exact congrArg (completeOfPowerSum · n) (funext fun k => map_qRatio f a k)

/-- Over the rationals the kernel at an integer is a sum of exponentials. -/
theorem kernelSeries_natCast (j : ℕ) :
    kernelSeries (j : ℚ) = ∑ i ∈ Finset.range j, rescale (((j : ℚ) - 1) / 2 - i) (exp ℚ) := by
  refine mul_right_cancel₀ (b := X * sinhSeries (1 : ℚ)) ?_ ?_
  · exact mul_ne_zero X_ne_zero fun h => sinhSeries_one_ne (by rw [h, map_zero])
  rw [mul_left_comm, kernelSeries_mul, X_mul_sinhSeries, X_mul_sinhSeries, Finset.sum_mul]
  simp only [smul_eq_mul, mul_one, mul_sub, exp_mul_exp_eq_exp_add]
  have h := Finset.sum_range_sub' (fun i : ℕ => rescale ((j : ℚ) / 2 - i) (exp ℚ)) j
  rw [Nat.cast_zero, sub_zero, show (j : ℚ) / 2 - j = -(2⁻¹ * j) by ring] at h
  rw [show (2⁻¹ : ℚ) * j = j / 2 by ring]
  rw [show -(2⁻¹ * (j : ℚ)) = -((j : ℚ) / 2) by ring] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2 <;> (congr 1; push_cast; ring)

/-- At `a = -j` the series is a polynomial of degree at most `j`. -/
theorem qSeries_neg_natCast (j : ℕ) {n : ℕ} (hn : j < n) : qSeries (-(j : R)) n = 0 := by
  suffices h : qSeries (-(j : ℚ)) n = 0 by
    have := map_qSeries (Algebra.ofId ℚ R) (-(j : ℚ)) n
    rw [h, map_zero, map_neg, map_natCast] at this
    exact this.symm
  have key : ∀ (c : ℕ → ℚ) (m n : ℕ), m < n →
      completeOfPowerSum (fun k => -∑ i ∈ Finset.range m, (rescale (c i) (exp ℚ)) ^ k) n = 0 := by
    intro c m
    induction m with
    | zero =>
      intro n hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn
      simp [completeOfPowerSum]
    | succ m ih =>
      intro n hn
      have hsplit : (fun k => -∑ i ∈ Finset.range (m + 1), (rescale (c i) (exp ℚ)) ^ k) =
          (fun k => -∑ i ∈ Finset.range m, (rescale (c i) (exp ℚ)) ^ k) +
            fun k => -(rescale (c m) (exp ℚ)) ^ k := by
        funext k
        rw [Pi.add_apply, Finset.sum_range_succ, neg_add]
      rw [hsplit, ← coeff_completeSeries, completeSeries_add, completeSeries_neg_pow, mul_sub,
        mul_one, map_sub, coeff_completeSeries, ih n (by omega), ← mul_assoc]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt hn)
      rw [coeff_succ_mul_X, coeff_mul_C, coeff_completeSeries, ih n (by omega), zero_mul,
        sub_zero]
  rw [qSeries, completeOfPowerSum_congr (fun k _ => ?_)]
  · exact key (fun i => ((j : ℚ) - 1) / 2 - i) j n hn
  · rw [qRatio_neg, qRatio, kernelSeries_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow, exp_pow_eq_rescale_exp, rescale_rescale, rescale_rescale, mul_comm]

/-- The coefficients of `y^n` of the vertex evaluated at the power sums of `l`, times `l^n`;
here `c = l²`. -/
def vertexSeries (c a : R) (n : ℕ) : PowerSeries R :=
  ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, C (c ^ x.1) * qSeries a x.1 * qSeries (-a) x.2

theorem vertexSeries_eq (c a : R) (n : ℕ) :
    vertexSeries c a n =
      completeOfPowerSum (fun k => C (c ^ k) * qRatio a k + qRatio (-a) k) n := by
  refine Eq.trans ?_ (completeOfPowerSum_add _ _ n).symm
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_pow, completeOfPowerSum_scale]
  rfl

/-- The vertex at the power sums `(l^k - l^(-k)) / ς(k)`. -/
theorem evalScaled_vertexCoeff (l : ℂˣ) (lam : ℂ) (a : ℂ) (n : ℕ) :
    evalScaled l lam (vertexCoeff a n) * HahnSeries.C ((l : ℂ) ^ n) =
      HahnSeries.ofPowerSeries ℤ ℂ (vertexSeries lam a n) := by
  have h₁ : ∀ p : ℕ → MvPolynomial ℕ (LaurentSeries ℂ), evalScaled l lam (completeOfPowerSum p n) =
      completeOfPowerSum (fun k => evalScaled l lam (p k)) n :=
    fun p => ringHom_completeOfPowerSum _ p n
  have h₂ : ∀ p : ℕ → PowerSeries ℂ, HahnSeries.ofPowerSeries ℤ ℂ (completeOfPowerSum p n) =
      completeOfPowerSum (fun k => HahnSeries.ofPowerSeries ℤ ℂ (p k)) n :=
    fun p => ringHom_completeOfPowerSum _ p n
  rw [map_pow, mul_comm, vertexCoeff, vertexSeries_eq, h₁, ← completeOfPowerSum_scale, h₂]
  refine completeOfPowerSum_congr (fun k hk => ?_) n
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hs : varsigma (k : ℂ) ≠ 0 := by
    rw [varsigma_eq, ne_eq, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective, mul_eq_zero]
    rintro (h | h)
    · exact X_ne_zero h
    · exact hk0 (by rw [← constantCoeff_sinhSeries (k : ℂ), h, map_zero])
  have hr : HahnSeries.ofPowerSeries ℤ ℂ (qRatio a k) * varsigma (k : ℂ) =
      varsigma ((k : ℂ) * a) := by
    rw [varsigma_eq, varsigma_eq, ← map_mul, ← qRatio_mul_sinhSeries]
    congr 1
    ring
  rw [evalScaled, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Nat.sub_add_cancel hk, map_add, map_mul (HahnSeries.ofPowerSeries ℤ ℂ),
    HahnSeries.ofPowerSeries_C,
    qRatio_neg, map_neg, ← hr]
  field_simp
  rw [← map_pow, mul_comm (HahnSeries.C ((l : ℂ) ^ k)), mul_assoc, ← map_mul,
    show ((l : ℂ) ^ k * (((l⁻¹ : ℂˣ) : ℂ) ^ k * (lam ^ k - 1))) = lam ^ k - 1 by
      rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul],
    map_sub, map_one]
  ring

end Homfly.TorusKnot
