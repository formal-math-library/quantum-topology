/-
Residues at the origin as coefficients of the vertex series.
-/
import Canon.Lemmas.Homfly.TorusKnot.Structure
import Canon.Lemmas.Homfly.TorusKnot.VertexSeries
import Canon.Lemmas.SymmetricFunction.CompleteSeries
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus

/-!
# Formal series and residues at the origin

Near `0` the functions `u1`, `u2`, `V^a` and `log V` have the series `t / (1 - t)` at `λ s` and at
`s`, `exp (∑ a (λ^k - 1) s^k / k)` and `∑ (λ^k - 1) s^k / k`.  So the residues that give the
coefficients in `ζ` are coefficients of formal series, polynomials in the exponent `a`, and the
derivative in `a` inserts `log V`.

## Main definitions

* `Homfly.TorusKnot.residuePolynomial`: the coefficient as a polynomial in `a`.

## Main results

* `Homfly.TorusKnot.residue_structureTerm_mul_vPow`: the residue is that coefficient.
* `Homfly.TorusKnot.residue_vLog_mul_structureTerm`: the residue with `log V` is its derivative.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion SymmetricFunction
open scoped Topology

/-- The residue of `h s / s ^ (n + 1)` at `0` for an integer `n`. -/
theorem residue_mul_inv_zpow {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (n : ℤ) :
    residue (fun s => h s * (s ^ (n + 1))⁻¹) 0 =
      if 0 ≤ n then PowerSeries.coeff n.toNat (taylorSeries h) else 0 := by
  split_ifs with hn
  · lift n to ℕ using hn
    rw [Int.toNat_natCast, coeff_taylorSeries hh]
    refine congrArg (fun F => residue F 0) (funext fun s => ?_)
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, div_eq_mul_inv]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n + 1 = -(k : ℤ) := ⟨(-(n + 1)).toNat, by omega⟩
    simp only [hk, zpow_neg, inv_inv, zpow_natCast]
    exact residue_eq_zero_of_analyticAt (by fun_prop)

/-- The inverse of `1 - c s` is analytic at `0`. -/
theorem analyticAt_inv_one_sub_mul (c : ℂ) : AnalyticAt ℂ (fun s => (1 - c * s)⁻¹) 0 :=
  AnalyticAt.fun_inv (by fun_prop) (by simp)

/-- The series of `1 / (1 - c s)`. -/
theorem taylorSeries_inv_one_sub_mul (c : ℂ) :
    taylorSeries (fun s => (1 - c * s)⁻¹) = JacobiTrudi.geomSeries c := by
  have hs : taylorSeries (fun s => 1 - c * s) = 1 - PowerSeries.C c * PowerSeries.X := by
    rw [show (fun s : ℂ => 1 - c * s) = fun s => 1 + -c * s by funext s; ring,
      taylorSeries_add analyticAt_const (by fun_prop),
      taylorSeries_mul analyticAt_const (show AnalyticAt ℂ (fun s : ℂ => s) 0 from analyticAt_id),
      taylorSeries_const, taylorSeries_const,
      taylorSeries_id, map_one, map_neg]
    ring
  have h1 : taylorSeries (fun s => (1 - c * s)⁻¹) * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
    rw [← hs, ← taylorSeries_mul (analyticAt_inv_one_sub_mul c) (by fun_prop),
      ← map_one (PowerSeries.C (R := ℂ)), ← taylorSeries_const]
    refine taylorSeries_congr ?_
    filter_upwards [(show ContinuousAt (fun s : ℂ => 1 - c * s) 0 by fun_prop).eventually_ne
      (show 1 - c * (0 : ℂ) ≠ 0 by simp)] with s hs
    exact inv_mul_cancel₀ hs
  exact left_inv_eq_right_inv h1 ((mul_comm _ _).trans (JacobiTrudi.geomSeries_mul c))

/-- The series of `c s / (1 - c s)`. -/
theorem taylorSeries_mul_div_one_sub (c : ℂ) :
    taylorSeries (fun s => c * s / (1 - c * s)) =
      PowerSeries.rescale c geometricTail := by
  simp only [div_eq_mul_inv]
  rw [taylorSeries_mul (by fun_prop) (analyticAt_inv_one_sub_mul c),
    taylorSeries_mul analyticAt_const (show AnalyticAt ℂ (fun s : ℂ => s) 0 from analyticAt_id),
    taylorSeries_const, taylorSeries_id,
    taylorSeries_inv_one_sub_mul, geometricTail, map_mul, PowerSeries.rescale_X]
  refine congrArg _ ?_
  ext n
  simp [JacobiTrudi.geomSeries, PowerSeries.coeff_rescale]

/-- The series of a power. -/
theorem taylorSeries_pow {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (p : ℕ) :
    taylorSeries (fun s => g s ^ p) = taylorSeries g ^ p := by
  induction p with
  | zero => simp [taylorSeries_const]
  | succ p ih =>
    simp only [pow_succ]
    rw [taylorSeries_mul (hg.fun_pow p) hg, ih]

/-- The series of the derivative of `log V`. -/
theorem taylorSeries_deriv_vLog (lam : ℂ) :
    taylorSeries (deriv (vLog lam)) = PowerSeries.mk fun n => lam ^ (n + 1) - 1 := by
  have he : deriv (vLog lam) =ᶠ[𝓝 0]
      fun s => -1 * (1 - 1 * s)⁻¹ + lam * (1 - lam * s)⁻¹ := by
    filter_upwards [eventually_hasDerivAt_vLog lam] with s hs
    rw [hs.deriv]
    simp [div_eq_mul_inv]
  rw [taylorSeries_congr he,
    taylorSeries_add (analyticAt_const.fun_mul (analyticAt_inv_one_sub_mul 1))
      (analyticAt_const.fun_mul (analyticAt_inv_one_sub_mul lam)),
    taylorSeries_mul analyticAt_const (analyticAt_inv_one_sub_mul 1),
    taylorSeries_mul analyticAt_const (analyticAt_inv_one_sub_mul lam), taylorSeries_const,
    taylorSeries_const, taylorSeries_inv_one_sub_mul, taylorSeries_inv_one_sub_mul]
  ext n
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  simp only [JacobiTrudi.geomSeries, PowerSeries.coeff_mk, one_pow, pow_succ']
  ring

/-- The series of `V^a`. -/
theorem taylorSeries_vPow (lam a : ℂ) :
    taylorSeries (vPow lam a) = completeSeries fun k => a * (lam ^ k - 1) := by
  refine eq_completeSeries (by simp [vPow, vLog]) ?_
  have he : deriv (vPow lam a) =ᶠ[𝓝 0] fun s => a * deriv (vLog lam) s * vPow lam a s := by
    filter_upwards [eventually_hasDerivAt_vLog lam] with s hs
    refine ((hs.const_mul a).cexp.deriv).trans ?_
    rw [hs.deriv, vPow, mul_comm]
  have hd : AnalyticAt ℂ (deriv (vLog lam)) 0 := (analyticAt_vLog lam).deriv
  rw [← taylorSeries_deriv, taylorSeries_congr he,
    taylorSeries_mul (analyticAt_const.fun_mul hd) (analyticAt_vPow lam a),
    taylorSeries_mul analyticAt_const hd, taylorSeries_const, taylorSeries_deriv_vLog]
  refine congrArg (· * _) ?_
  ext n
  simp [powerSumSeries]

/-- The series `∑ (λ^k - 1) t^k / k`. -/
def logSeries (lam : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => (lam ^ k - 1) / k

/-- The series of `log V`. -/
theorem taylorSeries_vLog (lam : ℂ) : taylorSeries (vLog lam) = logSeries lam := by
  refine PowerSeries.derivative.ext ?_ (by simp [vLog, logSeries])
  rw [← taylorSeries_deriv, taylorSeries_deriv_vLog, logSeries]
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  push_cast
  rw [div_mul_cancel₀]
  exact_mod_cast Nat.succ_ne_zero n

/-- The series `u1^p u2^q` with constant coefficients in the polynomials in `a`. -/
def tailSeries (lam : ℂ) (p q : ℕ) : PowerSeries (Polynomial ℂ) :=
  PowerSeries.map Polynomial.C (PowerSeries.rescale lam geometricTail ^ p * geometricTail ^ q)

/-- The coefficient of `t^n` of `exp (∑ a (λ^k - 1) t^k / k) u1^p u2^q`, a polynomial in `a`. -/
def residuePolynomial (lam : ℂ) (p q : ℕ) (n : ℤ) : Polynomial ℂ :=
  if 0 ≤ n then PowerSeries.coeff n.toNat
    (completeSeries (fun k => Polynomial.X * Polynomial.C (lam ^ k - 1)) * tailSeries lam p q)
  else 0

/-- Evaluation of the series with polynomial coefficients. -/
theorem map_eval_completeSeries (lam a : ℂ) :
    PowerSeries.map (Polynomial.evalRingHom a)
        (completeSeries fun k => Polynomial.X * Polynomial.C (lam ^ k - 1)) =
      completeSeries fun k => a * (lam ^ k - 1) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_completeSeries, coeff_completeSeries,
    ringHom_completeOfPowerSum]
  simp

/-- The value of the polynomial. -/
theorem eval_residuePolynomial (lam a : ℂ) (p q : ℕ) (n : ℤ) :
    (residuePolynomial lam p q n).eval a =
      if 0 ≤ n then PowerSeries.coeff n.toNat (completeSeries (fun k => a * (lam ^ k - 1)) *
        PowerSeries.rescale lam geometricTail ^ p * geometricTail ^ q) else 0 := by
  rw [residuePolynomial]
  split_ifs
  · rw [← Polynomial.coe_evalRingHom, ← PowerSeries.coeff_map, map_mul, map_eval_completeSeries,
      tailSeries, ← RingHom.comp_apply, ← PowerSeries.map_comp,
      show (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id ℂ from
        RingHom.ext fun x => by simp, PowerSeries.map_id]
    simp [mul_assoc]
  · simp

/-- The series of `u1^p u2^q V^a`. -/
theorem taylorSeries_u_mul_vPow (lam a : ℂ) (p q : ℕ) :
    AnalyticAt ℂ (fun s => u1 lam s ^ p * u2 s ^ q * vPow lam a s) 0 ∧
      taylorSeries (fun s => u1 lam s ^ p * u2 s ^ q * vPow lam a s) =
        completeSeries (fun k => a * (lam ^ k - 1)) *
          PowerSeries.rescale lam geometricTail ^ p * geometricTail ^ q := by
  have h1 : ∀ c : ℂ, AnalyticAt ℂ (fun s => c * s / (1 - c * s)) 0 := fun c =>
    AnalyticAt.fun_div (by fun_prop) (by fun_prop) (by simp)
  have h2 : (fun s => u2 s) = fun s : ℂ => 1 * s / (1 - 1 * s) := by
    funext s
    simp [u2]
  have hu1 : AnalyticAt ℂ (fun s => u1 lam s) 0 := h1 lam
  have hu2 : AnalyticAt ℂ (fun s => u2 s) 0 := h2 ▸ h1 1
  refine ⟨((hu1.fun_pow p).fun_mul (hu2.fun_pow q)).fun_mul (analyticAt_vPow lam a), ?_⟩
  rw [taylorSeries_mul ((hu1.fun_pow p).fun_mul (hu2.fun_pow q)) (analyticAt_vPow lam a),
    taylorSeries_mul (hu1.fun_pow p) (hu2.fun_pow q), taylorSeries_pow hu1, taylorSeries_pow hu2,
    taylorSeries_vPow, show taylorSeries (fun s => u1 lam s) = _ from
      taylorSeries_mul_div_one_sub lam, h2, taylorSeries_mul_div_one_sub, PowerSeries.rescale_one]
  simp only [RingHom.id_apply]
  ring

/-- **Residues are coefficients.** -/
theorem residue_structureTerm_mul_vPow (lam a : ℂ) (p q j : ℕ) (m : ℤ) :
    residue (fun s => structureTerm lam p q j s * vPow lam a s * (s ^ (m + 1))⁻¹) 0 =
      (residuePolynomial lam p q (m + j)).eval a := by
  obtain ⟨han, hT⟩ := taylorSeries_u_mul_vPow lam a p q
  rw [eval_residuePolynomial, ← hT, ← residue_mul_inv_zpow han]
  refine residue_congr ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  rw [structureTerm, show m + (j : ℤ) + 1 = (j : ℤ) + (m + 1) by ring,
    zpow_add₀ hs (j : ℤ) (m + 1), zpow_natCast, mul_inv, inv_pow]
  ring

/-- **The derivative in the exponent inserts `log V`.** -/
theorem residue_vLog_mul_structureTerm (lam a : ℂ) (p q j : ℕ) (m : ℤ) :
    residue (fun s => vLog lam s * (structureTerm lam p q j s * vPow lam a s * (s ^ (m + 1))⁻¹))
        0 = (Polynomial.derivative (residuePolynomial lam p q (m + j))).eval a := by
  obtain ⟨han, hT⟩ := taylorSeries_u_mul_vPow lam a p q
  have hres : residue (fun s => vLog lam s *
      (structureTerm lam p q j s * vPow lam a s * (s ^ (m + 1))⁻¹)) 0 =
        residue (fun s => (vLog lam s * (u1 lam s ^ p * u2 s ^ q * vPow lam a s)) *
          (s ^ (m + j + 1))⁻¹) 0 := by
    refine residue_congr ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [structureTerm, show m + (j : ℤ) + 1 = (j : ℤ) + (m + 1) by ring,
      zpow_add₀ hs (j : ℤ) (m + 1), zpow_natCast, mul_inv, inv_pow]
    ring
  rw [hres, residue_mul_inv_zpow ((analyticAt_vLog lam).fun_mul han),
    taylorSeries_mul (analyticAt_vLog lam) han, taylorSeries_vLog, hT, residuePolynomial]
  split_ifs with hn
  · set h := completeSeries (fun k => Polynomial.X * Polynomial.C (lam ^ k - 1)) with hh
    set D : Derivation ℚ (Polynomial ℂ) (Polynomial ℂ) :=
      Polynomial.derivative'.restrictScalars ℚ with hD
    have hmk : PowerSeries.map (Polynomial.evalRingHom a)
        (PowerSeries.mk fun i => D (completeOfPowerSum
          (fun k => Polynomial.X * Polynomial.C (lam ^ k - 1)) i)) =
        logSeries lam * completeSeries fun k => a * (lam ^ k - 1) := by
      ext i
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, derivation_completeOfPowerSum, map_sum,
        PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, ringHom_completeOfPowerSum, coeff_completeSeries, logSeries,
        PowerSeries.coeff_mk, Algebra.smul_def, map_mul, div_eq_inv_mul]
      simp only [hD, Derivation.restrictScalars_apply, Polynomial.derivative'_apply,
        Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_C, one_mul,
        mul_zero, add_zero]
      simp [IsScalarTower.algebraMap_apply ℚ ℂ (Polynomial ℂ)]
    have hdn : Polynomial.derivative (PowerSeries.coeff (m + j).toNat (h * tailSeries lam p q)) =
        PowerSeries.coeff (m + j).toNat ((PowerSeries.mk fun i => D (completeOfPowerSum
          (fun k => Polynomial.X * Polynomial.C (lam ^ k - 1)) i)) * tailSeries lam p q) := by
      simp only [PowerSeries.coeff_mul, map_sum, hh, coeff_completeSeries, PowerSeries.coeff_mk]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [tailSeries, hD, ← map_pow, -map_mul, PowerSeries.coeff_map]
    rw [hdn, ← Polynomial.coe_evalRingHom, ← PowerSeries.coeff_map,
      map_mul (PowerSeries.map _), hmk, tailSeries,
      ← RingHom.comp_apply, ← PowerSeries.map_comp,
      show (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id ℂ from
        RingHom.ext fun x => by simp, PowerSeries.map_id]
    simp [mul_assoc]
  · simp

end Homfly.TorusKnot
