/-
Kähler forms of the resolved conifold that are asymptotic to the form of the cone without a rate.
-/
import Canon.Lemmas.FurtherProofs.Refutations.ConeRate.SlowPotential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Kähler forms without a rate

The standard Kähler form of the resolved conifold with a small multiple of the form of a slow
potential is a Kähler form of the same area of the zero section. On the level `e^s` it differs from
the form of the cone by the multiple `1 / (1 + s)`, in every derivative: it is asymptotic to that
form, but not by an exponential rate.

## Main results

* `FurtherProofs.ConeRate.exists_isKahlerForm_slowForm`
* `FurtherProofs.ConeRate.pullback_conifoldDiscrepancy_slowForm`
* `FurtherProofs.ConeRate.exists_iteratedFDeriv_slowForm_le`
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Metric Real Set
open FurtherProofs.OoguriVafa
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.ConeRate

variable (ℓ : (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ)

/-- The standard form with the multiple `t` of the form of the slow potential. -/
def slowForm (c t : ℝ) (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ :=
  standardForm c x + t • potentialForm (slowPotential ℓ) x

/-- For small `t` these are Kähler forms. -/
theorem exists_isKahlerForm_slowForm : ∃ t > 0, ∀ c > 0, IsKahlerForm (slowForm ℓ c t) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_potentialForm_le_of_bounded (contDiff_slowPotential ℓ)
    (exists_norm_fderiv_fderiv_slowPotential_le ℓ)
  have ht : 0 < (2 * C)⁻¹ := by positivity
  refine ⟨(2 * C)⁻¹, ht, fun c hc => isKahlerForm_add (contDiff_slowPotential ℓ) hC hc ?_⟩
  rw [abs_of_pos ht, mul_inv, inv_mul_cancel_right₀ hC0.ne']
  norm_num

/-- The area of the zero section. -/
theorem zeroSectionArea_slowForm (c t : ℝ) : zeroSectionArea (slowForm ℓ c t) = 4 * π * c := by
  have h1 (θ φ : ℝ) : HasDerivAt (fun t => sphericalPoint t φ)
      ![cos θ * cos φ, cos θ * sin φ, -sin θ] θ := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact (hasDerivAt_sin θ).mul_const (cos φ)
    · exact (hasDerivAt_sin θ).mul_const (sin φ)
    · exact hasDerivAt_cos θ
  have h2 (θ φ : ℝ) : HasDerivAt (fun t => sphericalPoint θ t)
      ![sin θ * -sin φ, sin θ * cos φ, 0] φ := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact (hasDerivAt_cos φ).const_mul (sin θ)
    · exact (hasDerivAt_sin φ).const_mul (sin θ)
    · exact hasDerivAt_const φ (cos θ)
  have h3 (θ φ : ℝ) : slowForm ℓ c t (sphericalPoint θ φ, 0)
      ![deriv (fun t => (sphericalPoint t φ, (0 : Fin 2 → Fin 2 → ℂ))) θ,
        deriv (fun t => (sphericalPoint θ t, (0 : Fin 2 → Fin 2 → ℂ))) φ] = c * sin θ := by
    rw [((h1 θ φ).prodMk (hasDerivAt_const θ _)).deriv,
      ((h2 θ φ).prodMk (hasDerivAt_const φ _)).deriv]
    simp [slowForm, standardForm, coneForm_apply, areaForm_apply, sphericalPoint,
      potentialForm_apply (contDiff_slowPotential ℓ)]
    left
    linear_combination sin θ * (sin θ ^ 2 + cos θ ^ 2) * sin_sq_add_cos_sq φ +
      sin θ * sin_sq_add_cos_sq θ
  simp only [zeroSectionArea, sphereIntegral, h3, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_sin, smul_eq_mul]
  simp
  ring

/-- The discrepancy, moved by the Liouville flow from the level `e^s`. -/
theorem pullback_conifoldDiscrepancy_slowForm (c t : ℝ) {s : ℝ} (hs : 0 ≤ s)
    {y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hy : y ∈ regularSet) :
    pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy (slowForm ℓ c t)) y =
      linePart c y + (t * (exp s * (1 + s)⁻¹)) •
        hessianForm (sliceHessian (slowFamily ℓ) ((1 + s)⁻¹, (retractedMap y).2))
          (fderiv ℝ retractedMap y) := by
  refine (pullbackTwoForm_conifoldDiscrepancy_add (contDiff_slowPotential ℓ) c t s hy).trans
    (congrArg (linePart c y + ·) (twoForm_ext fun u v => ?_))
  simp only [fderiv_fderiv_slowPotential ℓ hs, hessianForm_apply,
    ContinuousAlternatingMap.smul_apply, smul_apply, smul_eq_mul]
  ring

/-- **These forms are asymptotic to the form of the cone**, without a rate. -/
theorem exists_iteratedFDeriv_slowForm_le (c t : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀, ∀ s ≥ s₀, ∀ a ∈ cotangentSphere, ‖a.2‖ = 1 →
      ‖iteratedFDeriv ℝ k (pullbackTwoForm (liouvilleFlow s)
        (conifoldDiscrepancy (slowForm ℓ c t))) a‖ ≤ ε * exp s := by
  let f : ℝ × (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) →
      (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ := fun p =>
    hessianForm (sliceHessian (slowFamily ℓ) (p.1, (retractedMap p.2).2))
      (fderiv ℝ retractedMap p.2)
  let r : ℝ × (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) →
      ℝ × (Fin 2 → Fin 2 → ℂ) := fun p => (p.1, (retractedMap p.2).2)
  let U : Set (ℝ × (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) :=
    {p | p.2 ∈ regularSet} ∩ r ⁻¹' slowDomain
  let K : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
    {a | a ∈ cotangentSphere ∧ ‖a.2‖ = 1}
  have hr {p} (hp : p ∈ {p : ℝ × (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) |
      p.2 ∈ regularSet}) : ContDiffAt ℝ ∞ r p :=
    contDiffAt_fst.prodMk ((contDiffAt_retractedMap p.2 hp).snd.comp p contDiffAt_snd)
  have hU : IsOpen U := ContinuousOn.isOpen_inter_preimage
    (fun p hp => (hr hp).continuousAt.continuousWithinAt)
    (isOpen_regularSet.preimage continuous_snd) isOpen_slowDomain
  have hf : ContDiffOn ℝ ∞ f U := fun p hp => by
    have h1 := ((contDiffAt_retractedMap p.2 hp.1).fderiv_right (m := ∞) (by simp)).comp p
      contDiffAt_snd
    have h2 := ((contDiffOn_sliceHessian_slowFamily ℓ).contDiffAt
      (isOpen_slowDomain.mem_nhds hp.2)).comp p (hr hp.1)
    exact (contDiffAt_hessianForm h2 h1).contDiffWithinAt
  have hreg {a} (ha : a ∈ K) : a ∈ regularSet :=
    mem_regularSet a ha.1 fun h => by simpa [h] using ha.2
  have hKU : Icc (0 : ℝ) 1 ×ˢ K ⊆ U := fun p hp => by
    refine ⟨hreg hp.2, mem_slowDomain hp.1.1 ?_⟩
    have h := sum_normSq_conifoldMap hp.2.1 fun h => by simpa [h] using hp.2.2
    simp only [squareSum, r, retractedMap, cotangentRetraction_eq hp.2.1, h, hp.2.2]
    norm_num
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod isCompact_unitCotangentSphere
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_slice_le hU hf hK hKU k
  obtain ⟨D, hD⟩ := exists_norm_iteratedFDeriv_slice_le (f := fun p => linePart c p.2) hU
    (fun p hp => ((contDiffAt_linePart c p.2 hp.1).comp p contDiffAt_snd).contDiffWithinAt) hK hKU k
  refine ⟨max 0 (2 * max D (|t| * C) / ε), fun s hs a ha hp => ?_⟩
  have hs0 : 0 ≤ s := (le_max_left _ _).trans hs
  have hs1 : max D (|t| * C) ≤ ε / 2 * s := by
    have h := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hs)
    linarith
  have hp' : ((1 + s)⁻¹, a) ∈ Icc (0 : ℝ) 1 ×ˢ K :=
    ⟨⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩, ha, hp⟩
  have heq : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy (slowForm ℓ c t)) =ᶠ[𝓝 a]
      fun y => linePart c y + (t * (exp s * (1 + s)⁻¹)) • f ((1 + s)⁻¹, y) := by
    filter_upwards [isOpen_regularSet.mem_nhds (hreg ⟨ha, hp⟩)] with y hy
    exact pullback_conifoldDiscrepancy_slowForm ℓ c t hs0 hy
  have h1 : ContDiffAt ℝ k (linePart c) a :=
    (contDiffAt_linePart c a (hreg ⟨ha, hp⟩)).of_le (mod_cast le_top)
  have h2 : ContDiffAt ℝ k (fun y => f ((1 + s)⁻¹, y)) a :=
    ((hf.contDiffAt (hU.mem_nhds (hKU hp'))).comp a
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (mod_cast le_top)
  have h3 : |t| * ‖iteratedFDeriv ℝ k (fun y => f ((1 + s)⁻¹, y)) a‖ ≤ ε / 2 * (1 + s) :=
    (mul_le_mul_of_nonneg_left (hC _ hp') (abs_nonneg t)).trans
      ((le_max_right _ _).trans (hs1.trans (by gcongr; linarith)))
  have h4 : ‖iteratedFDeriv ℝ k (linePart c) a‖ ≤ ε / 2 * exp s :=
    (hD _ hp').trans ((le_max_left _ _).trans (hs1.trans (by
      gcongr
      linarith [add_one_le_exp s])))
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds, fun_iteratedFDeriv_add_apply h1 (h2.const_smul _),
    iteratedFDeriv_const_smul_apply' h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ exp s * (1 + s)⁻¹)]
  have h5 : exp s * (1 + s)⁻¹ * (|t| * ‖iteratedFDeriv ℝ k (fun y => f ((1 + s)⁻¹, y)) a‖) ≤
      exp s * (1 + s)⁻¹ * (ε / 2 * (1 + s)) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h6 : exp s * (1 + s)⁻¹ * (ε / 2 * (1 + s)) = ε / 2 * exp s := by field_simp
  linarith

end FurtherProofs.ConeRate

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
