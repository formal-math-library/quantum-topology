/-
The annulus amplitudes of a torus knot.
-/
import Canon.Lemmas.Homfly.TorusKnot.Curve
import Canon.Lemmas.Homfly.TorusKnot.Junction
import Canon.Lemmas.TopologicalRecursion.LaurentCoefficient
import Canon.Lemmas.TopologicalVertex.Evaluation

/-!
# The annulus function of a torus knot

The bidifferential `ds dt / (s - t)²` less its double pole in `X` has iterated residues at the
origin that are bilinear in the Taylor coefficients of a power of `V`.

## Main results

* `FurtherTheory.SpectralCurve.taylorSeries_quotient_pow`: the Taylor series of `V^(-Q)`.
* `FurtherTheory.SpectralCurve.hasResidue_annulus`: the iterated residue against `1 / X` twice.
* `FurtherTheory.SpectralCurve.annulus_two`, `FurtherTheory.SpectralCurve.annulus_three`: its value
  for `P = 2` and `P = 3`.
-/

noncomputable section

namespace FurtherTheory.SpectralCurve

open Filter TopologicalRecursion SymmetricFunction Homfly.TorusKnot
open scoped Topology Nat

variable {P Q : ℕ} {l : ℂˣ}

/-- The function `1 - c s` is not zero near the origin. -/
theorem eventually_one_sub_ne_zero (c : ℂ) : ∀ᶠ s in 𝓝 (0 : ℂ), 1 - c * s ≠ 0 :=
  (show ContinuousAt (fun s : ℂ => 1 - c * s) 0 by fun_prop).eventually_ne (by simp)

/-- The power `V^(-Q)` near the origin. -/
theorem taylorSeries_quotient_pow (L : ℂ) (Q : ℕ) :
    AnalyticAt ℂ (fun s => ((1 - s) / (1 - L * s)) ^ Q) 0 ∧
      taylorSeries (fun s => ((1 - s) / (1 - L * s)) ^ Q) =
        completeSeries fun k => Q * (L ^ k - 1) := by
  refine ⟨by fun_prop (disch := simp), ?_⟩
  rw [← taylorSeries_vPow]
  refine taylorSeries_congr ?_
  filter_upwards [eventually_one_sub_ne_zero 1, eventually_one_sub_ne_zero L] with s h1 h2
  rw [one_mul] at h1
  rw [vPow, vLog, Complex.exp_nat_mul, Complex.exp_sub, Complex.exp_log h1, Complex.exp_log h2]

/-- The residue of `g t / t^(n + 1)` is a Taylor coefficient. -/
theorem hasCircleResidue_div_pow_zero {g F : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (n : ℕ)
    (hF : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F t = g t / t ^ (n + 1)) :
    HasCircleResidue F 0 (PowerSeries.coeff n (taylorSeries g)) := by
  have := (hasCircleResidue_div_pow hg n).congr (g := F) (by simpa using hF)
  simpa [taylorSeries] using this

/-- The double pole `1 / (t - s)²` at `t = 0`. -/
theorem taylorSeries_inv_sub_sq {s : ℂ} (hs : s ≠ 0) :
    AnalyticAt ℂ (fun t => 1 / (t - s) ^ 2) 0 ∧
      taylorSeries (fun t => 1 / (t - s) ^ 2) =
        PowerSeries.mk fun k => (k + 1) / s ^ (k + 2) := by
  have h1 := analyticAt_inv_one_sub_mul s⁻¹
  have he : (fun t => 1 / (t - s) ^ 2) =
      fun t => 1 / s ^ 2 * ((1 - s⁻¹ * t)⁻¹ * (1 - s⁻¹ * t)⁻¹) := funext fun t => by
    rw [show t - s = -(s * (1 - s⁻¹ * t)) by field_simp; ring, neg_sq, mul_pow, one_div, mul_inv,
      one_div, ← mul_inv (1 - s⁻¹ * t), sq (1 - s⁻¹ * t)]
  rw [he]
  refine ⟨analyticAt_const.fun_mul (h1.fun_mul h1), ?_⟩
  rw [taylorSeries_mul analyticAt_const (h1.fun_mul h1), taylorSeries_mul h1 h1,
    taylorSeries_inv_one_sub_mul, taylorSeries_const]
  ext k
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Finset.sum_congr rfl (g := fun _ => s⁻¹ ^ k) fun x hx => by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      simp [JacobiTrudi.geomSeries, pow_add]]
  simp only [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, inv_pow, pow_add]
  push_cast
  field_simp

/-- The Taylor coefficients of `V^(-Q)`. -/
def powerCoeff (Q : ℕ) (l : ℂˣ) : ℕ → ℂ :=
  completeOfPowerSum fun k => (Q : ℂ) * (((l : ℂ) ^ 2) ^ k - 1)

/-- The inverse of `X`. -/
theorem inv_spectralX (P Q : ℕ) (l : ℂˣ) (t : ℂ) : (spectralX P Q l t)⁻¹ =
    (l : ℂ) ^ ((Q : ℤ) - P) * ((1 - t) / (1 - (l : ℂ) ^ 2 * t)) ^ Q / t ^ P := by
  rw [spectralX_natCast, show (l : ℂ) ^ ((P : ℤ) - Q) = ((l : ℂ) ^ ((Q : ℤ) - P))⁻¹ by
    rw [← zpow_neg, neg_sub], mul_inv, mul_inv, inv_inv, ← inv_pow (_ / _), inv_div]
  ring

/-- The function `X` is analytic at the origin. -/
theorem analyticAt_spectralX (P Q : ℕ) (l : ℂˣ) : AnalyticAt ℂ (spectralX P Q l) 0 := by
  simp only [funext (spectralX_natCast P Q l)]
  fun_prop (disch := simp)

/-- **The first residue.**  Against `1 / X` the annulus function has this residue at `t = 0`. -/
theorem hasResidue_annulus_inner (hP : 0 < P) {s : ℂ} (hs : s ≠ 0) (hX : spectralX P Q l s ≠ 0)
    {W : ℂ → ℂ} (hW : ∀ t, t ≠ s → W t = 1 / (t - s) ^ 2) :
    HasResidue (fun t => (W t - deriv (spectralX P Q l) t * deriv (spectralX P Q l) s /
        (spectralX P Q l t - spectralX P Q l s) ^ 2) / spectralX P Q l t) 0
      ((l : ℂ) ^ ((Q : ℤ) - P) * (∑ k ∈ Finset.range P, (k + 1) / s ^ (k + 2) *
          powerCoeff Q l (P - 1 - k)) -
        P * deriv (spectralX P Q l) s / spectralX P Q l s ^ 2) := by
  obtain ⟨p, rfl⟩ : ∃ p, P = p + 1 := ⟨P - 1, by omega⟩
  set X := spectralX (p + 1 : ℕ) Q l with hXdef
  obtain ⟨hw, hwT⟩ := taylorSeries_quotient_pow ((l : ℂ) ^ 2) Q
  obtain ⟨hd, hdT⟩ := taylorSeries_inv_sub_sq hs
  set w : ℂ → ℂ := fun s => ((1 - s) / (1 - (l : ℂ) ^ 2 * s)) ^ Q with hwdef
  have h1 : HasCircleResidue (fun t => 1 / (t - s) ^ 2 / X t) 0
      ((l : ℂ) ^ ((Q : ℤ) - (p + 1 : ℕ)) * ∑ k ∈ Finset.range (p + 1), (k + 1) / s ^ (k + 2) *
          powerCoeff Q l (p - k)) := by
    have h := hasCircleResidue_div_pow_zero (g := fun t => (l : ℂ) ^ ((Q : ℤ) - (p + 1 : ℕ)) *
      (1 / (t - s) ^ 2 * w t)) (F := fun t => 1 / (t - s) ^ 2 / X t)
      (analyticAt_const.fun_mul (hd.fun_mul hw)) p (Eventually.of_forall fun t => by
        rw [div_eq_mul_inv (1 / (t - s) ^ 2), hXdef, inv_spectralX]
        ring)
    rw [taylorSeries_mul analyticAt_const (hd.fun_mul hw), taylorSeries_mul hd hw, hdT, hwT,
      taylorSeries_const, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa [coeff_completeSeries, powerCoeff] using h
  have hXa : AnalyticAt ℂ X 0 := analyticAt_spectralX (p + 1) Q l
  have hX0 : X 0 = 0 := by rw [hXdef, spectralX_natCast]; simp
  have h2 : HasCircleResidue (fun t => deriv X t * deriv X s / (X t - X s) ^ 2 / X t) 0
      (((p + 1 : ℕ) : ℂ) * deriv X s / X s ^ 2) := by
    have hg : AnalyticAt ℂ (fun t => ((p + 1 : ℕ) + t * (Q / (1 - t) -
        Q * (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * t))) * (deriv X s / (X t - X s) ^ 2)) 0 := by
      refine AnalyticAt.fun_mul (by fun_prop (disch := simp)) (analyticAt_const.fun_div
        ((hXa.fun_sub analyticAt_const).fun_pow 2) ?_)
      simpa [hX0] using hX
    have h := hasCircleResidue_div_pow_zero hg 0
      (F := fun t => deriv X t * deriv X s / (X t - X s) ^ 2 / X t) ?_
    · simpa [hX0, mul_div_assoc] using h
    · have n1 : ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 1 := eventually_ne_nhds zero_ne_one
      have n2 : ∀ᶠ t in 𝓝 (0 : ℂ), (l : ℂ) ^ 2 * t ≠ 1 :=
        (show ContinuousAt (fun t : ℂ => (l : ℂ) ^ 2 * t) 0 by fun_prop).eventually_ne (by simp)
      filter_upwards [nhdsWithin_le_nhds (n1.and n2), self_mem_nhdsWithin] with t ⟨m1, m2⟩
        (m0 : t ≠ 0)
      have h3 := spectralDx_eq (P := p + 1) (Q := Q) m0 m1 m2
      rw [spectralDx, logDeriv_apply, ← hXdef] at h3
      rw [show ∀ x y z w : ℂ, x * y / z / w = x / w * (y / z) from fun x y z w => by ring, h3,
        zero_add, pow_one, eq_div_iff m0]
      generalize deriv X s / _ = r
      rw [mul_right_comm]
      congr 1
      rw [add_sub_assoc, add_mul, div_mul_cancel₀ _ m0, mul_comm t]
  have h3 := ((h1.add (h2.const_mul (-1))).congr
    (g := fun t => (W t - deriv X t * deriv X s / (X t - X s) ^ 2) / X t)
      (nhdsWithin_le_nhds ((eventually_ne_nhds hs.symm).mono fun t ht => by
        rw [hW t ht]; ring))).hasResidue
  rwa [neg_one_mul, ← sub_eq_add_neg] at h3

/-- **The second residue.** -/
theorem hasResidue_annulus_outer (P Q : ℕ) (l : ℂˣ) :
    HasResidue (fun s => ((l : ℂ) ^ ((Q : ℤ) - P) * (∑ k ∈ Finset.range P, (k + 1) / s ^ (k + 2) *
          powerCoeff Q l (P - 1 - k)) -
        P * deriv (spectralX P Q l) s / spectralX P Q l s ^ 2) / spectralX P Q l s) 0
      ((l : ℂ) ^ (2 * ((Q : ℤ) - P)) * ∑ k ∈ Finset.range P, (k + 1) *
        powerCoeff Q l (P - 1 - k) * powerCoeff Q l (P + 1 + k)) := by
  obtain ⟨hw, hwT⟩ := taylorSeries_quotient_pow ((l : ℂ) ^ 2) Q
  set w : ℂ → ℂ := fun s => ((1 - s) / (1 - (l : ℂ) ^ 2 * s)) ^ Q with hwdef
  have h1 : HasCircleResidue (fun s => ∑ k ∈ Finset.range P, (l : ℂ) ^ (2 * ((Q : ℤ) - P)) *
      ((k + 1) * powerCoeff Q l (P - 1 - k)) * (w s / s ^ (P + 1 + k + 1))) 0
      (∑ k ∈ Finset.range P, (l : ℂ) ^ (2 * ((Q : ℤ) - P)) *
        ((k + 1) * powerCoeff Q l (P - 1 - k)) * powerCoeff Q l (P + 1 + k)) := by
    refine hasCircleResidue_sum _ fun k _ => HasCircleResidue.const_mul _ ?_
    have h := hasCircleResidue_div_pow_zero hw (P + 1 + k) (Eventually.of_forall fun _ => rfl)
    rwa [hwT, coeff_completeSeries] at h
  have hXa := analyticAt_spectralX P Q l
  have hm : MeromorphicAt (fun s => -(P / 2 : ℂ) * (spectralX P Q l s)⁻¹ ^ 2) 0 :=
    (MeromorphicAt.const _ 0).mul (hXa.meromorphicAt.inv.pow 2)
  have h2 := hasCircleResidue_residue hm.deriv
  rw [residue_deriv hm] at h2
  have h3 := ((h1.add (h2.const_mul (-1))).congr (g := fun s => ((l : ℂ) ^ ((Q : ℤ) - P) *
    (∑ k ∈ Finset.range P, (k + 1) / s ^ (k + 2) * powerCoeff Q l (P - 1 - k)) -
        P * deriv (spectralX P Q l) s / spectralX P Q l s ^ 2) / spectralX P Q l s) ?_).hasResidue
  · simpa [Finset.mul_sum, mul_assoc] using h3
  · filter_upwards [nhdsWithin_le_nhds ((eventually_one_sub_ne_zero 1).and
      ((eventually_one_sub_ne_zero ((l : ℂ) ^ 2)).and hXa.eventually_analyticAt)),
      self_mem_nhdsWithin] with s ⟨m1, m2, m3⟩ (m0 : s ≠ 0)
    rw [one_mul] at m1
    have hX : spectralX P Q l s ≠ 0 := by
      rw [spectralX_natCast]
      exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ l.ne_zero) (pow_ne_zero _ m0))
        (pow_ne_zero _ (div_ne_zero m2 m1))
    have hd := ((m3.differentiableAt.hasDerivAt.fun_inv hX).fun_pow 2).const_mul (-(P / 2 : ℂ))
    rw [hd.deriv, sub_div, sub_eq_add_neg]
    congr 1
    · rw [div_eq_mul_inv (_ * _), inv_spectralX, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [two_mul, zpow_add₀ l.ne_zero, hwdef, show P + 1 + k + 1 = k + 2 + P by ring, pow_add]
      field_simp
      ring
    · push_cast
      field_simp

/-- **The annulus amplitude of `T(P, Q)` with one winding at each end**: the iterated residue of
`ω₀,₂`, less the double pole in `X`, against `1 / X` in both variables. -/
theorem hasResidue_annulus (hP : 0 < P) {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
    {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} (h : IsGenusZeroInvariants dx dy R σ ω) :
    ∃ A : ℂ → ℂ, (∀ᶠ s in 𝓝[≠] (0 : ℂ), HasResidue (fun t => (ω 0 2 ![t, s] -
        deriv (spectralX P Q l) t * deriv (spectralX P Q l) s /
          (spectralX P Q l t - spectralX P Q l s) ^ 2) / spectralX P Q l t) 0 (A s)) ∧
      HasResidue (fun s => A s / spectralX P Q l s) 0
        ((l : ℂ) ^ (2 * ((Q : ℤ) - P)) * ∑ k ∈ Finset.range P, (k + 1) *
          powerCoeff Q l (P - 1 - k) * powerCoeff Q l (P + 1 + k)) := by
  refine ⟨_, ?_, hasResidue_annulus_outer P Q l⟩
  filter_upwards [nhdsWithin_le_nhds (eventually_one_sub_ne_zero ((l : ℂ) ^ 2)),
    nhdsWithin_le_nhds (eventually_one_sub_ne_zero 1), self_mem_nhdsWithin] with s h2 h1
      (h0 : s ≠ 0)
  refine hasResidue_annulus_inner hP h0 ?_ fun t ht => by simpa using h.2.2.1 ![t, s] ht
  rw [one_mul] at h1
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ l.ne_zero) (pow_ne_zero _ h0))
    (pow_ne_zero _ (div_ne_zero h2 h1))

/-- Newton's recursion for the Taylor coefficients of `V^(-Q)`. -/
theorem powerCoeff_succ (Q : ℕ) (l : ℂˣ) (n : ℕ) : powerCoeff Q l (n + 1) =
    (∑ i ∈ Finset.range (n + 1), Q * (((l : ℂ) ^ 2) ^ (i + 1) - 1) * powerCoeff Q l (n - i)) /
      (n + 1) := by
  have h := TopologicalVertex.natCast_mul_completeOfPowerSum
    (fun k : ℕ => (Q : ℂ) * (((l : ℂ) ^ 2) ^ k - 1)) n
  rw [Nat.cast_add_one] at h
  rw [eq_div_iff (Nat.cast_add_one_ne_zero n), mul_comm]
  exact h

/-- **The annulus amplitude of `T(2, Q)`.** -/
theorem annulus_two (Q : ℕ) (l : ℂˣ) :
    ∑ k ∈ Finset.range 2, ((k : ℂ) + 1) * powerCoeff Q l (2 - 1 - k) * powerCoeff Q l (2 + 1 + k) =
      ((l : ℂ) ^ 2 - 1) * Q * ((l : ℂ) ^ 2 * (Q + 1) - Q + 1) *
        ((l : ℂ) ^ 4 * (Q + 1) * (Q + 2) - 2 * (l : ℂ) ^ 2 * Q ^ 2 + Q ^ 2 - 3 * Q + 2) / 4 := by
  have h0 : powerCoeff Q l 0 = 1 := by rw [powerCoeff, completeOfPowerSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, powerCoeff_succ, h0, Nat.reduceSub,
    Nat.reduceAdd, Nat.sub_zero]
  push_cast
  ring

/-- **The annulus amplitude of `T(3, Q)`.** -/
theorem annulus_three (Q : ℕ) (l : ℂˣ) :
    ∑ k ∈ Finset.range 3, ((k : ℂ) + 1) * powerCoeff Q l (3 - 1 - k) * powerCoeff Q l (3 + 1 + k) =
      Q * ((l : ℂ) ^ 12 * (Q + 1) ^ 2 * (Q + 2) ^ 2 * (Q + 3) -
        6 * (l : ℂ) ^ 10 * Q * (Q + 1) ^ 2 * (Q + 2) ^ 2 +
        3 * (l : ℂ) ^ 8 * Q * (Q + 1) ^ 2 * (5 * Q * (Q + 1) - 4) -
        4 * (l : ℂ) ^ 6 * Q * (5 * Q ^ 4 - 7 * Q ^ 2 + 2) +
        3 * (l : ℂ) ^ 4 * (Q - 1) ^ 2 * Q * (5 * (Q - 1) * Q - 4) -
        6 * (l : ℂ) ^ 2 * Q * (Q ^ 2 - 3 * Q + 2) ^ 2 +
        (Q - 3) * (Q ^ 2 - 3 * Q + 2) ^ 2) / 24 := by
  have h0 : powerCoeff Q l 0 = 1 := by rw [powerCoeff, completeOfPowerSum]
  have h1 := powerCoeff_succ Q l 0
  have h2 := powerCoeff_succ Q l 1
  have h3 := powerCoeff_succ Q l 2
  have h4 := powerCoeff_succ Q l 3
  have h5 := powerCoeff_succ Q l 4
  have h6 := powerCoeff_succ Q l 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd,
    Nat.sub_zero, h0] at h1 h2 h3 h4 h5 h6 ⊢
  push_cast at *
  ring_nf at h1
  rw [h1] at h2
  ring_nf at h2
  rw [h1, h2] at h3
  ring_nf at h3
  rw [h1, h2, h3] at h4
  ring_nf at h4
  rw [h1, h2, h3, h4] at h5
  ring_nf at h5
  rw [h1, h2, h3, h4, h5] at h6
  ring_nf at h6
  rw [h1, h2, h4, h5, h6]
  ring

end FurtherTheory.SpectralCurve
