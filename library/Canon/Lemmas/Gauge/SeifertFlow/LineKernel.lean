/-
Covariantly holomorphic invariant sections of lines over the base of Seifert blocks.
-/
import Canon.Lemmas.Gauge.SeifertFlow.HolomorphicCusp
import Canon.Lemmas.Manifold3.SeifertBlocks.CuspModel
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The kernel of a line

The line with the integers `n` has over the base the unitary connection `d + I ν` with
`ν = connectionForm n β`, which is `n i / β i` times the angular form near the `i`-th cusp.
This form
is the conjugate differential of the potential `lineWeight n β`, so a section is covariantly
holomorphic exactly if its quotient by the exponential of the potential is holomorphic. The
covariantly holomorphic sections bounded at the cusps against given powers of the cusp radii
therefore are counted by the floors of the exponents.

* `Gauge.SeifertFlow.connectionForm_eq_neg_fderiv_lineWeight`: the potential.
* `Gauge.SeifertFlow.isCovariantHolomorphicAt_exp_mul_iff`: the holomorphic sections.
* `Gauge.SeifertFlow.isCovariantAntiholomorphicAt_iff_conj`: the conjugate line.
* `Gauge.SeifertFlow.map_poleSpace_weightMul`, `Gauge.SeifertFlow.finrank_lineKernel`: the count.
* `Gauge.SeifertFlow.finrank_lineKernel_alternating`: the signed count of the four spaces of a
  line, for sections and for forms in the cone metric.
-/

open Filter Topology Asymptotics Module Manifold3.SeifertBlocks
open scoped ComplexConjugate ContDiff

noncomputable section

namespace Gauge.SeifertFlow

/-- The primitive of the cut-off over the radius of a cusp, `0` from the radius `3/4` on. -/
def cuspPotential (r : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..r, Real.smoothTransition (3 - 4 * s) / s

/-- The potential of the line with the integers `n`. -/
def lineWeight (n β : Fin 3 → ℤ) (z : ℂ) : ℝ :=
  ∑ i, (n i : ℝ) / β i * cuspPotential (cuspRadius i z)

/-- The integrand is continuous at the positive radii. -/
private theorem continuousAt_integrand {s : ℝ} (hs : 0 < s) :
    ContinuousAt (fun s : ℝ => Real.smoothTransition (3 - 4 * s) / s) s :=
  ((Real.smoothTransition.continuous.comp
    (continuous_const.sub (continuous_const.mul continuous_id))).continuousAt).div
      continuousAt_id hs.ne'

/-- The integrand is integrable between positive radii. -/
private theorem intervalIntegrable_integrand {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s : ℝ => Real.smoothTransition (3 - 4 * s) / s) MeasureTheory.volume
      a b :=
  ContinuousOn.intervalIntegrable fun _ hs =>
    (continuousAt_integrand ((lt_min ha hb).trans_le hs.1)).continuousWithinAt

/-- The derivative of the potential of a cusp. -/
theorem hasDerivAt_cuspPotential {r : ℝ} (hr : 0 < r) :
    HasDerivAt cuspPotential (Real.smoothTransition (3 - 4 * r) / r) r :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_integrand one_pos hr)
    (ContinuousAt.stronglyMeasurableAtFilter (isOpen_Ioi (a := (0 : ℝ)))
      (fun _ hs => continuousAt_integrand hs) r hr)
    (continuousAt_integrand hr)

/-- The potential of a cusp vanishes from the radius `1` on. -/
theorem cuspPotential_eq_zero {r : ℝ} (hr : 1 ≤ r) : cuspPotential r = 0 := by
  rw [cuspPotential, intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_]
  · simp
  · rw [Set.uIcc_of_le hr] at hs
    simp [Real.smoothTransition.zero_of_nonpos (by linarith [hs.1] : 3 - 4 * s ≤ 0)]

/-- Up to the radius `1/2` the potential of a cusp is the logarithm up to a constant. -/
theorem cuspPotential_eq_log {r : ℝ} (h0 : 0 < r) (hr : r ≤ 1 / 2) :
    cuspPotential r = Real.log r + (cuspPotential (1 / 2) - Real.log (1 / 2)) := by
  have h : cuspPotential r - cuspPotential (1 / 2) = Real.log (r / (1 / 2)) := by
    rw [cuspPotential, cuspPotential, intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_integrand one_pos h0)
      (intervalIntegrable_integrand one_pos one_half_pos),
      ← integral_inv_of_pos one_half_pos h0]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_ge hr] at hs
    simp [Real.smoothTransition.one_of_one_le (by linarith [hs.2] : 1 ≤ 3 - 4 * s)]
  rw [Real.log_div h0.ne' (by norm_num)] at h
  linarith

/-- Inside a cusp only its logarithm is left, up to a constant. -/
theorem lineWeight_eq (n β : Fin 3 → ℤ) {i : Fin 3} {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1)
    (hr : cuspRadius i z ≤ 1 / 2) : lineWeight n β z = (n i : ℝ) / β i *
      (Real.log (cuspRadius i z) + (cuspPotential (1 / 2) - Real.log (1 / 2))) := by
  rw [lineWeight, Finset.sum_eq_single i
    (fun j _ hj => by rw [cuspPotential_eq_zero (one_le_cuspRadius h0 (by linarith) hj), mul_zero])
    (by simp), cuspPotential_eq_log (cuspRadius_pos h0 h1 i) hr]

/-- The derivative of the logarithm of the norm. -/
private theorem hasFDerivAt_log_norm {x : ℂ} (hx : x ≠ 0) :
    HasFDerivAt (fun y : ℂ => Real.log ‖y‖)
      (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ x⁻¹)) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.log (by positivity)).const_smul (1 / 2 : ℝ)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · ext η
    have hn := Complex.normSq_eq_norm_sq x
    simp [Complex.inner, Complex.inv_re, Complex.inv_im, hn]
    ring
  · simp [Real.log_pow]

/-- The derivative of the potential of the `i`-th cusp on the plane. -/
theorem hasFDerivAt_cuspPotential_cuspRadius (i : Fin 3) {z : ℂ} (hz : z ∈ puncturedPlane) :
    HasFDerivAt (fun y => cuspPotential (cuspRadius i y))
      ((cuspWeight i z * cuspSign i) •
        Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (z - puncture i)⁻¹)) z := by
  obtain ⟨h0, h1⟩ := mem_puncturedPlane.mp hz
  have hev : ∀ᶠ y in 𝓝 z, cuspRadius i y =
      Real.exp (cuspSign i * Real.log ‖y - puncture i‖ + Real.log 4) := by
    filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with y hy
    obtain ⟨g0, g1⟩ := mem_puncturedPlane.mp hy
    have hy1 : y - 1 ≠ 0 := sub_ne_zero.mpr g1
    fin_cases i <;> simp [cuspRadius, cuspSign, puncture, Real.exp_add, Real.exp_neg,
      Real.exp_log, g0, hy1] <;> ring
  have hlog : HasFDerivAt (fun y : ℂ => Real.log ‖y - puncture i‖)
      (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (z - puncture i)⁻¹)) z := by
    refine (((hasFDerivAt_log_norm (sub_puncture_ne_zero h0 h1 i)).comp z
      ((hasFDerivAt_id z).sub_const (puncture i)))).congr_fderiv ?_
    ext η
    simp
  have hr := (((hlog.const_mul (cuspSign i)).add_const (Real.log 4)).exp).congr_of_eventuallyEq hev
  refine ((hasDerivAt_cuspPotential (cuspRadius_pos h0 h1 i)).comp_hasFDerivAt z hr).congr_fderiv ?_
  rw [← hev.self_of_nhds]
  ext η
  have := (cuspRadius_pos h0 h1 i).ne'
  simp [cuspWeight]
  field_simp

/-- The potential is differentiable away from `0` and `1`. -/
theorem differentiableAt_lineWeight (n β : Fin 3 → ℤ) {z : ℂ} (hz : z ∈ puncturedPlane) :
    DifferentiableAt ℝ (lineWeight n β) z :=
  DifferentiableAt.fun_sum fun i _ =>
    (hasFDerivAt_cuspPotential_cuspRadius i hz).differentiableAt.const_mul _

/-- **The potential of a line.** The connection form of the line is the conjugate differential of
its potential. -/
theorem connectionForm_eq_neg_fderiv_lineWeight (n β : Fin 3 → ℤ) {z : ℂ}
    (hz : z ∈ puncturedPlane) (η : ℂ) :
    connectionForm n β z η = -fderiv ℝ (lineWeight n β) z (Complex.I * η) := by
  have hd := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasFDerivAt_cuspPotential_cuspRadius i hz).const_mul ((n i : ℝ) / β i)
  change _ = -fderiv ℝ (fun y => ∑ i, (n i : ℝ) / β i * cuspPotential (cuspRadius i y)) z _
  rw [hd.fderiv]
  simp only [connectionForm, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', Complex.imCLM_apply,
    Complex.reCLM_apply, smul_eq_mul, ← Finset.sum_neg_distrib, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The line with the opposite integers has the opposite connection form. -/
theorem connectionForm_neg (n β : Fin 3 → ℤ) (z : ℂ) :
    connectionForm (-n) β z = -connectionForm n β z := by
  ext η
  simp [connectionForm, neg_div, Finset.sum_neg_distrib]

/-- A section is covariantly holomorphic at `z` for the connection form `A`. -/
def IsCovariantHolomorphicAt (A : ℂ → ℂ →L[ℝ] ℝ) (S : ℂ → ℂ) (z : ℂ) : Prop :=
  DifferentiableAt ℝ S z ∧ ∀ η, fderiv ℝ S z (Complex.I * η) +
    A z (Complex.I * η) * Complex.I * S z =
    Complex.I * (fderiv ℝ S z η + A z η * Complex.I * S z)

/-- A section is covariantly antiholomorphic at `z` for the connection form `A`. -/
def IsCovariantAntiholomorphicAt (A : ℂ → ℂ →L[ℝ] ℝ) (S : ℂ → ℂ) (z : ℂ) : Prop :=
  DifferentiableAt ℝ S z ∧ ∀ η, fderiv ℝ S z (Complex.I * η) +
    A z (Complex.I * η) * Complex.I * S z =
    -(Complex.I * (fderiv ℝ S z η + A z η * Complex.I * S z))

/-- Antiholomorphic sections are the conjugates of the holomorphic ones of the conjugate line. -/
theorem isCovariantAntiholomorphicAt_iff_conj (A : ℂ → ℂ →L[ℝ] ℝ) (S : ℂ → ℂ) (z : ℂ) :
    IsCovariantAntiholomorphicAt A S z ↔
      IsCovariantHolomorphicAt (fun w => -A w) (fun w => conj (S w)) z := by
  have hd : DifferentiableAt ℝ (fun w => conj (S w)) z ↔ DifferentiableAt ℝ S z :=
    Complex.conjCLE.comp_differentiableAt_iff
  refine and_congr hd.symm (forall_congr' fun η => ?_)
  have hf : ∀ v, fderiv ℝ (fun w => conj (S w)) z v = conj (fderiv ℝ S z v) := fun v => by
    rw [show (fun w => conj (S w)) = Complex.conjCLE ∘ S from rfl, Complex.conjCLE.comp_fderiv]
    rfl
  rw [hf, hf, ← (starRingEnd ℂ).injective.eq_iff]
  simp only [map_neg, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_apply, Complex.ofReal_neg]
  constructor <;> intro h <;> linear_combination h

/-- **The potential.** A section is covariantly holomorphic exactly if its quotient by the
exponential of the potential is holomorphic. -/
theorem isCovariantHolomorphicAt_exp_mul_iff (n β : Fin 3 → ℤ) (F : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ puncturedPlane) :
    IsCovariantHolomorphicAt (connectionForm n β)
      (fun w => (Real.exp (lineWeight n β w) : ℂ) * F w) z ↔ DifferentiableAt ℂ F z := by
  have hu := (differentiableAt_lineWeight n β hz).hasFDerivAt
  have hμd : HasFDerivAt (fun w => (Real.exp (lineWeight n β w) : ℂ)) (Complex.ofRealCLM.comp
      (Real.exp (lineWeight n β z) • fderiv ℝ (lineWeight n β) z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hu.exp
  have hμ0 : ∀ w, (Real.exp (lineWeight n β w) : ℂ) ≠ 0 :=
    fun w => Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [IsCovariantHolomorphicAt, differentiableAt_complex_iff_differentiableAt_real]
  have hiff : DifferentiableAt ℝ (fun w => (Real.exp (lineWeight n β w) : ℂ) * F w) z ↔
      DifferentiableAt ℝ F z := by
    refine ⟨fun h => ?_, hμd.differentiableAt.mul⟩
    refine ((hμd.differentiableAt.inv (hμ0 z)).mul h).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    simp
  rw [hiff]
  refine and_congr_right fun hF => ?_
  have hS : ∀ v, fderiv ℝ (fun w => (Real.exp (lineWeight n β w) : ℂ) * F w) z v =
      (Real.exp (lineWeight n β z) : ℂ) *
        (fderiv ℝ (lineWeight n β) z v * F z + fderiv ℝ F z v) := fun v => by
    rw [(hμd.fun_mul hF.hasFDerivAt).fderiv]
    simp
    ring
  have hA := connectionForm_eq_neg_fderiv_lineWeight n β hz
  have hII : ∀ v : ℂ, Complex.I * (Complex.I * v) = -v := fun v => by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  simp only [hS, hA, hII, map_neg, neg_neg, Complex.ofReal_neg, smul_eq_mul]
  constructor
  · intro h
    refine mul_left_cancel₀ (hμ0 z) ?_
    have h1 := h 1
    simp only [mul_one] at h1
    linear_combination h1 - (Real.exp (lineWeight n β z) : ℂ) * F z *
      fderiv ℝ (lineWeight n β) z Complex.I * Complex.I_mul_I
  · intro h η
    have hη : ∀ v : ℂ, fderiv ℝ F z v = v * fderiv ℝ F z 1 := fun v => by
      conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by simp, map_add, map_smul,
        map_smul, h]
      rw [Complex.real_smul, Complex.real_smul]
      linear_combination fderiv ℝ F z 1 * Complex.re_add_im v
    rw [hη (Complex.I * η), hη η]
    linear_combination
      ((Real.exp (lineWeight n β z) : ℂ) * F z * fderiv ℝ (lineWeight n β) z (Complex.I * η)) *
        Complex.I_mul_I

/-- The covariantly holomorphic sections of a line, zero at `0` and `1`, that are bounded at each
cusp against the power `w i` of its radius. -/
def lineKernel (n β : Fin 3 → ℤ) (w : Fin 3 → ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {S | (∀ z ∈ puncturedPlane, IsCovariantHolomorphicAt (connectionForm n β) S z) ∧
    S 0 = 0 ∧ S 1 = 0 ∧ ∀ i,
      (fun ξ => ((‖ξ‖ ^ w i : ℝ) : ℂ) * S (cusp i ξ)) =O[𝓝[≠] 0] fun _ => (1 : ℂ)}
  add_mem' {S T} h₁ h₂ := ⟨fun z hz => ⟨(h₁.1 z hz).1.add (h₂.1 z hz).1, fun η => by
      rw [fderiv_add (h₁.1 z hz).1 (h₂.1 z hz).1]
      simp only [add_apply, Pi.add_apply]
      linear_combination (h₁.1 z hz).2 η + (h₂.1 z hz).2 η⟩,
    by simp [h₁.2.1, h₂.2.1], by simp [h₁.2.2.1, h₂.2.2.1],
    fun i => by simpa [mul_add] using (h₁.2.2.2 i).add (h₂.2.2.2 i)⟩
  zero_mem' := ⟨fun z _ => ⟨differentiableAt_const 0, fun η => by simp⟩, rfl, rfl,
    fun i => by simpa using isBigO_zero (E' := ℂ) (fun _ : ℂ => (1 : ℂ)) (𝓝[≠] 0)⟩
  smul_mem' c S h := ⟨fun z hz => ⟨(h.1 z hz).1.const_smul c, fun η => by
      rw [fderiv_const_smul (h.1 z hz).1]
      simp only [smul_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination c * (h.1 z hz).2 η⟩,
    by simp [h.2.1], by simp [h.2.2.1],
    fun i => by simpa [mul_left_comm] using (h.2.2.2 i).const_mul_left c⟩


/-- Multiplication by the exponential of a potential. -/
def weightMul (n β : Fin 3 → ℤ) : (ℂ → ℂ) ≃ₗ[ℂ] ℂ → ℂ where
  toFun F w := (Real.exp (lineWeight n β w) : ℂ) * F w
  map_add' F G := funext fun w => mul_add _ _ _
  map_smul' c F := funext fun w => mul_left_comm _ _ _
  invFun S w := (Real.exp (-lineWeight n β w) : ℂ) * S w
  left_inv F := funext fun w => by
    change _ * (_ * _) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  right_inv S := funext fun w => by
    change _ * (_ * _) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp

/-- The sections of a line are the holomorphic functions with the floors of the exponents as the
orders of the poles. -/
theorem map_poleSpace_weightMul {β : Fin 3 → ℤ} (hβ : ∀ i, 0 < β i) (n m : Fin 3 → ℤ) :
    (poleSpace ((n 1 + m 1) / β 1) ((n 2 + m 2) / β 2) ((n 0 + m 0) / β 0)).map
        (weightMul n β).toLinearMap =
      lineKernel n β fun i => (m i : ℝ) / β i := by
  have key : ∀ F : ℂ → ℂ, weightMul n β F ∈ lineKernel n β (fun i => (m i : ℝ) / β i) ↔
      F ∈ poleSpace ((n 1 + m 1) / β 1) ((n 2 + m 2) / β 2) ((n 0 + m 0) / β 0) := fun F => by
    rw [mem_poleSpace_iff_cusp (k := fun i => (n i + m i) / β i)]
    change ((∀ z ∈ puncturedPlane, _) ∧ _ ∧ _ ∧ _) ↔ _
    have hfirst : (∀ z ∈ puncturedPlane,
        IsCovariantHolomorphicAt (connectionForm n β) (weightMul n β F) z) ↔
          DifferentiableOn ℂ F puncturedPlane :=
      ⟨fun h z hz => ((isCovariantHolomorphicAt_exp_mul_iff n β F hz).mp
        (h z hz)).differentiableWithinAt, fun h z hz =>
          (isCovariantHolomorphicAt_exp_mul_iff n β F hz).mpr
            (h.differentiableAt (isOpen_puncturedPlane.mem_nhds hz))⟩
    refine (and_congr_left' hfirst).trans (and_congr_right fun hF => and_congr (by simp [weightMul])
      (and_congr (by simp [weightMul]) (forall_congr' fun i => ?_)))
    have hfun : (fun ξ : ℂ => F (![4 / ξ, ξ / 4, 1 + ξ / 4] i)) = fun ξ => F (cusp i ξ) := by
      fin_cases i <;> rfl
    have hmem : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), cusp i ξ ∈ puncturedPlane := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with ξ hξ hξ1
      exact mem_puncturedPlane.mpr (cusp_ne hξ (mem_ball_zero_iff.mp hξ1) i)
    have hd : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun ξ => F (cusp i ξ)) ξ := by
      filter_upwards [hmem, self_mem_nhdsWithin] with ξ hξ hξ0
      have hne : ξ ≠ 0 := hξ0
      refine DifferentiableAt.comp ξ (hF.differentiableAt (isOpen_puncturedPlane.mem_nhds hξ)) ?_
      fin_cases i <;> simp [cusp] <;> fun_prop (disch := exact hne)
    rw [hfun]
    have he : (fun ξ => ((‖ξ‖ ^ ((m i : ℝ) / β i) : ℝ) : ℂ) * weightMul n β F (cusp i ξ))
        =ᶠ[𝓝[≠] 0] fun ξ => (Real.exp ((n i : ℝ) / β i *
          (cuspPotential (1 / 2) - Real.log (1 / 2))) : ℂ) *
            (((‖ξ‖ ^ (((n i + m i : ℤ) : ℝ) / β i) : ℝ) : ℂ) * F (cusp i ξ)) := by
      filter_upwards [hmem, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) (one_half_pos (α := ℝ)))]
        with ξ hξ hξ0 hξ1
      obtain ⟨g0, g1⟩ := mem_puncturedPlane.mp hξ
      have hr := cuspRadius_cusp i (ξ := ξ)
      have hle : cuspRadius i (cusp i ξ) ≤ 1 / 2 := hr ▸ mem_closedBall_zero_iff.mp hξ1
      simp only [weightMul, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [lineWeight_eq n β g0 g1 hle, hr, ← mul_assoc, ← mul_assoc,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.rpow_def_of_pos (norm_pos_iff.mpr hξ0),
        Real.rpow_def_of_pos (norm_pos_iff.mpr hξ0), ← Real.exp_add, ← Real.exp_add]
      congr 3
      push_cast
      ring
    rw [isBigO_congr he EventuallyEq.rfl,
      isBigO_const_mul_left_iff (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
    exact isBigO_norm_rpow_mul_iff (hβ i) hd
  ext S
  rw [Submodule.mem_map_equiv, ← key, LinearEquiv.apply_symm_apply]

/-- **The count of a line.** The covariantly holomorphic sections bounded against the powers
`m i / β i` of the cusp radii have twice one plus the sum of the floors of `(n i + m i) / β i`
real dimensions, or none. -/
theorem finrank_lineKernel {β : Fin 3 → ℤ} (hβ : ∀ i, 0 < β i) (n m : Fin 3 → ℤ) :
    finrank ℝ (lineKernel n β fun i => (m i : ℝ) / β i) =
      2 * (1 + ∑ i, (n i + m i) / β i).toNat := by
  rw [← finrank_real_poleSpace_cusp, ← map_poleSpace_weightMul hβ n m]
  exact ((weightMul _ _).restrictScalars ℝ).finrank_map_eq
    ((poleSpace _ _ _).restrictScalars ℝ)

/-- The exponents of the cone metric: a form `q dz` is bounded in it exactly if `q` is bounded
against the powers `coneExponent β i / β i` of the cusp radii. -/
def coneExponent (β : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![-β 0 - 1, β 1 - 1, β 2 - 1]

/-- **The signed count of a line.** Its sections, its forms of type `(1, 0)`, and these two for the
conjugate line are counted with the signs `+`, `+`, `-`, `-` by twice the sum of floor and ceiling
of the isotropies. -/
theorem finrank_lineKernel_alternating {β : Fin 3 → ℤ} (hβ : ∀ i, 0 < β i) (n : Fin 3 → ℤ) :
    (finrank ℝ (lineKernel n β fun _ => 0) : ℤ)
      + finrank ℝ (lineKernel n β fun i => (coneExponent β i : ℝ) / β i)
      - finrank ℝ (lineKernel (-n) β fun _ => 0)
      - finrank ℝ
          (lineKernel (-n) β fun i => (coneExponent β i : ℝ) / β i) =
      2 * ∑ i, floorCeil (β i) (n i) := by
  have h0 : ∀ k : Fin 3 → ℤ,
      finrank ℝ (lineKernel k β fun _ => 0) =
        2 * (1 + ∑ i, k i / β i).toNat := fun k => by
    have h := finrank_lineKernel hβ k 0
    rw [show (fun i => (((0 : Fin 3 → ℤ) i : ℤ) : ℝ) / β i) = fun _ => 0 by funext i; simp] at h
    simpa using h
  have h1 : ∀ k : Fin 3 → ℤ,
      1 + ∑ i, (k i + coneExponent β i) / β i = (∑ i, -(-k i / β i)) - 1 := fun k => by
    have hc : ∀ i : Fin 3, (k i - 1) / β i = -(-k i / β i) - 1 := fun i => by
      have h := Int.mul_ediv_add_emod (-k i) (β i)
      have h' := Int.emod_nonneg (-k i) (hβ i).ne'
      have h'' := Int.emod_lt_of_pos (-k i) (hβ i)
      refine le_antisymm (Int.lt_add_one_iff.mp ?_) ?_
      · rw [Int.ediv_lt_iff_lt_mul (hβ i)]
        linarith
      · rw [Int.le_ediv_iff_mul_le (hβ i)]
        linarith
    have hs : ∀ i : Fin 3, (k i + β i - 1) / β i = (k i - 1) / β i + 1 := fun i => by
      rw [show k i + β i - 1 = k i - 1 + 1 * β i by ring, Int.add_mul_ediv_right _ _ (hβ i).ne']
    have hd : (k 0 + (-β 0 - 1)) / β 0 = (k 0 - 1) / β 0 - 1 := by
      rw [show k 0 + (-β 0 - 1) = k 0 - 1 + (-1) * β 0 by ring,
        Int.add_mul_ediv_right _ _ (hβ 0).ne']
      ring
    simp only [Fin.sum_univ_three, coneExponent, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ← add_sub_assoc]
    rw [← add_sub_assoc] at hd
    rw [hd, hs, hs, hc, hc, hc]
    ring
  rw [h0, h0, finrank_lineKernel hβ, finrank_lineKernel hβ, h1, h1, ← poleCount_alternating]
  simp only [Pi.neg_apply, neg_neg]
  push_cast
  ring

end Gauge.SeifertFlow
