/-
A negative hyperbolic end: its monodromy has two negative eigenvalues and it deforms to a scalar.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A negative hyperbolic potential

The potential `z ↦ π z + a e^{2πit} z̄` is the model of a negative hyperbolic end: in the frame
turning by half a turn its flow is the hyperbolic one, so its monodromy has the eigenvalues
`-eᵃ` and `-e⁻ᵃ`.  Shrinking `a` to zero keeps it nondegenerate, since the turned solution would
have to be antiperiodic and grows exponentially.

## Main results

* `GaugeAnalysis.negativeHyperbolicPotential`, `GaugeAnalysis.complexPart_negativeHyperbolic`.
* `GaugeAnalysis.exists_monodromy_negativeHyperbolic`: the eigenvalues `-eᵃ` and `-e⁻ᵃ`.
* `GaugeAnalysis.isEllipticDeformation_negativeHyperbolic`: the deformation to the scalar `π`.
* `GaugeAnalysis.isCanonicalFraming_negativeHyperbolic`: a border carried along it is canonical.
-/

open scoped ContDiff RealInnerProductSpace
open Set SingularInstanton FarFloer.Taubes

noncomputable section

namespace GaugeAnalysis

/-- The potential `z ↦ π z + a e^{2πit} z̄` of a negative hyperbolic end. -/
def negativeHyperbolicPotential (a t : ℝ) : ℂ →L[ℝ] ℂ :=
  (Real.pi : ℂ) • ContinuousLinearMap.id ℝ ℂ +
    ((a : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) •
      Complex.conjCLE.toContinuousLinearMap

theorem negativeHyperbolicPotential_apply (a t : ℝ) (z : ℂ) :
    negativeHyperbolicPotential a t z = (Real.pi : ℂ) * z +
      (a : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) * (starRingEnd ℂ) z := by
  simp [negativeHyperbolicPotential]

/-- Its complex linear part is the scalar `π`. -/
theorem complexPart_negativeHyperbolic (a t : ℝ) :
    complexPart (negativeHyperbolicPotential a t) =
      (Real.pi : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
  ext z
  simp only [complexPart, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, mulI,
    negativeHyperbolicPotential_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Complex.real_smul]
  simp
  linear_combination ((1 / 2 : ℂ) * ((a : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I) *
    (starRingEnd ℂ) z - Real.pi * z)) * Complex.I_mul_I

/-- A function whose derivative is `c` times itself, antiperiodic over time one, is zero. -/
private theorem eq_zero_of_antiperiodic {u : ℝ → ℝ} {c : ℝ} (hu : ∀ t, HasDerivAt u (c * u t) t)
    (h1 : u 1 = -u 0) (t : ℝ) : u t = 0 := by
  have hd : ∀ x, HasDerivAt (fun x => u x * Real.exp (-(c * x))) 0 x := fun x =>
    ((hu x).fun_mul (((hasDerivAt_id x).const_mul c).fun_neg.exp)).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv)
  have h0 : u 0 = 0 := by
    have e := hc 1 0
    simp [h1] at e
    nlinarith [Real.exp_pos (-c), mul_comm (u 0) (Real.exp (-c))]
  have e := hc t 0
  simp [h0] at e
  exact e

/-- It is nondegenerate for every `a`. -/
theorem isNondegeneratePotential_negativeHyperbolic (a : ℝ) :
    IsNondegeneratePotential (negativeHyperbolicPotential a) := by
  intro ξ hd hp he
  let η : ℝ → ℂ := fun t => Complex.exp ((-(Real.pi * t) : ℝ) * Complex.I) * ξ t
  have hη : ∀ t, HasDerivAt η (Complex.I * (a : ℂ) * (starRingEnd ℂ) (η t)) t := fun t => by
    have h1 := ((((hasDerivAt_id t).const_mul Real.pi).fun_neg).ofReal_comp.mul_const
      Complex.I).cexp.fun_mul (hd t).hasDerivAt
    refine h1.congr_deriv ?_
    have h := he t
    rw [negativeHyperbolicPotential_apply] at h
    have hconj : (starRingEnd ℂ) (η t) =
        Complex.exp ((Real.pi * t : ℝ) * Complex.I) * (starRingEnd ℂ) (ξ t) := by
      simp [η, ← Complex.exp_conj]
    have hexp : Complex.exp ((-(Real.pi * t) : ℝ) * Complex.I) *
        Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) =
          Complex.exp ((Real.pi * t : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [hconj]
    simp only [id_eq, mul_one, Complex.ofReal_neg]
    push_cast at h hexp ⊢
    linear_combination (-Complex.I * Complex.exp (-(↑Real.pi * ↑t) * Complex.I)) * h +
      (Complex.exp (-(↑Real.pi * ↑t) * Complex.I) * deriv ξ t) * Complex.I_mul_I +
      (Complex.I * (a : ℂ) * (starRingEnd ℂ) (ξ t)) * hexp
  have h1 : η 1 = -η 0 := by
    have e : Complex.exp ((-(Real.pi * 1) : ℝ) * Complex.I) = -1 := by
      rw [mul_one, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    have := hp 0
    simp only [zero_add] at this
    simp only [η, e, this]
    simp
  have hre : ∀ t, HasDerivAt (fun t => (η t).re) (a * (η t).im) t := fun t =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hη t)).congr_deriv (by simp)
  have him : ∀ t, HasDerivAt (fun t => (η t).im) (a * (η t).re) t := fun t =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hη t)).congr_deriv (by simp)
  funext t
  have hu := eq_zero_of_antiperiodic (u := fun t => (η t).re + (η t).im) (c := a)
    (fun t => ((hre t).fun_add (him t)).congr_deriv (by ring)) (by simp [h1]; ring) t
  have hv := eq_zero_of_antiperiodic (u := fun t => (η t).re - (η t).im) (c := -a)
    (fun t => ((hre t).fun_sub (him t)).congr_deriv (by ring)) (by simp [h1]; ring) t
  have h0 : η t = 0 := Complex.ext (by simp; linarith) (by simp; linarith)
  exact (mul_eq_zero.1 h0).resolve_left (Complex.exp_ne_zero _)

/-- **Its monodromy has the negative eigenvalues `-eᵃ` and `-e⁻ᵃ`**. -/
theorem exists_monodromy_negativeHyperbolic (a : ℝ) :
    ∃ F : ℝ → ℂ →L[ℝ] ℂ, F 0 = 1 ∧
      (∀ t, HasDerivAt F (mulI.comp (negativeHyperbolicPotential a t) * F t) t) ∧
      F 1 (1 + Complex.I) = (-Real.exp a) • (1 + Complex.I) ∧
      F 1 (1 - Complex.I) = (-Real.exp (-a)) • (1 - Complex.I) := by
  let A : ℝ → ℂ := fun t => Complex.exp ((Real.pi * t : ℝ) * Complex.I) * (Real.cosh (a * t) : ℝ)
  let B : ℝ → ℂ := fun t =>
    Complex.exp ((Real.pi * t : ℝ) * Complex.I) * (Complex.I * (Real.sinh (a * t) : ℝ))
  let F : ℝ → ℂ →L[ℝ] ℂ := fun t =>
    A t • ContinuousLinearMap.id ℝ ℂ + B t • Complex.conjCLE.toContinuousLinearMap
  refine ⟨F, ?_, fun t => ?_, ?_, ?_⟩
  · ext z
    simp [F, A, B]
  · have hE : HasDerivAt (fun t => Complex.exp ((Real.pi * t : ℝ) * Complex.I))
        (Complex.exp ((Real.pi * t : ℝ) * Complex.I) * ((Real.pi : ℂ) * Complex.I)) t := by
      simpa using ((((hasDerivAt_id t).const_mul Real.pi).ofReal_comp).mul_const Complex.I).cexp
    have hA : HasDerivAt A _ t :=
      hE.fun_mul (((hasDerivAt_id t).const_mul a).cosh.ofReal_comp)
    have hB : HasDerivAt B _ t :=
      hE.fun_mul ((((hasDerivAt_id t).const_mul a).sinh.ofReal_comp).const_mul Complex.I)
    refine ((hA.smul_const (ContinuousLinearMap.id ℝ ℂ)).fun_add
      (hB.smul_const Complex.conjCLE.toContinuousLinearMap)).congr_deriv ?_
    have hexp : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) *
        Complex.exp (-((Real.pi * t : ℝ) * Complex.I)) =
          Complex.exp ((Real.pi * t : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    ext z
    simp [F, A, B, mulI, negativeHyperbolicPotential_apply, ← Complex.exp_conj,
      -Complex.ofReal_cosh, -Complex.ofReal_sinh]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hexp
    linear_combination
      (-Complex.I * a * ((Real.cosh (a * t) : ℝ) * (starRingEnd ℂ) z -
        Complex.I * (Real.sinh (a * t) : ℝ) * z)) * hexp +
      (a * Complex.exp (Real.pi * t * Complex.I) * (Real.sinh (a * t) : ℝ) * z) * Complex.I_mul_I
  · rw [← Real.cosh_add_sinh a]
    apply Complex.ext <;> simp [F, A, B, -Complex.ofReal_cosh, -Complex.ofReal_sinh,
      -Real.cosh_add_sinh] <;> ring
  · rw [← Real.cosh_add_sinh (-a)]
    apply Complex.ext <;> simp [F, A, B, -Complex.ofReal_cosh, -Complex.ofReal_sinh,
      -Real.cosh_add_sinh]
    ring

/-- **It deforms to the scalar `π` through nondegenerate potentials.** -/
theorem isEllipticDeformation_negativeHyperbolic (a : ℝ) :
    IsEllipticDeformation (fun r => negativeHyperbolicPotential ((1 - r) * a))
      (negativeHyperbolicPotential a) := by
  refine ⟨by simp, by unfold negativeHyperbolicPotential; fun_prop, fun r _ => ⟨?_, fun t => ?_,
    fun t v w => ?_, isNondegeneratePotential_negativeHyperbolic _⟩, fun t v => ?_⟩
  · have hc : ContDiff ℝ ∞ fun t : ℝ => (((1 - r) * a : ℝ) : ℂ) *
        Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) :=
      contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp)
    exact contDiff_const.add (hc.smul contDiff_const)
  · ext z
    simp only [negativeHyperbolicPotential_apply]
    have e : Complex.exp ((2 * Real.pi * (t + 1) : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [e, Complex.exp_two_pi_mul_I, mul_one]
  · simp [negativeHyperbolicPotential_apply, Complex.inner]
    ring
  · simp [negativeHyperbolicPotential_apply]
    ring

/-- A border carried along that deformation to a complex framing, the left side keeping the
scalar `π`, is a canonical framing of the negative hyperbolic potential. -/
theorem isCanonicalFraming_negativeHyperbolic (a : ℝ) {b : Border CylinderField CylinderField}
    (h : IsCarriedToComplex
      (fun r => cylinderOperator (switchedPotential (negativeHyperbolicPotential ((1 - r) * a))
        fun _ => (Real.pi : ℂ) • ContinuousLinearMap.id ℝ ℂ))
      (fun f s t => Complex.I * f s t) (fun f s t => Complex.I * f s t) cylinderFields
      cylinderFields cylinderForms b) :
    IsCanonicalFraming (negativeHyperbolicPotential a) b :=
  ⟨_, isEllipticDeformation_negativeHyperbolic a, by
    simpa only [complexPart_negativeHyperbolic] using h⟩

end GaugeAnalysis

end
