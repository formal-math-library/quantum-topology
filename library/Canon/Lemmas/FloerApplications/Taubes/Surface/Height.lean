/-
Height functions on a punctured Riemann surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.SurfaceOperator
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.Manifold.ComplexModel
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Heights on a punctured surface

A height is a smooth real function on a punctured surface that near each puncture is a multiple of
the real part of the coordinate of the end.  Its exponentials are the weights of the operators on
the surface.

## Main definition

* `FarFloer.Taubes.IsHeight v σ a H`: the function `H` is a height with the slopes `a`.

## Main result

* `FarFloer.Taubes.exists_isHeight`: heights exist.
* `FarFloer.Taubes.IsHeight.eventually_surfaceOperator`: their derivatives.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {a H : v.Domain → ℝ}

variable (v σ a H) in
/-- The function `H` is smooth off the punctures, and near a puncture `p` it is `a p` times the real
part of the coordinate of the end. -/
structure IsHeight : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H v.interior
  eventually_eq (p : v.Domain) : p ∈ v.punctures →
    ∀ᶠ z in 𝓝[≠] p, H z = a p * (endCoordinate v p (σ p) z).re

theorem re_endCoordinate (p : v.Domain) (ε : ℤˣ) (z : v.Domain) :
    (endCoordinate v p ε z).re =
      -((ε : ℤ) / (2 * Real.pi)) * Real.log ‖chartAt ℂ p z - chartAt ℂ p p‖ := by
  have h : endCoordinate v p ε z = ((-((ε : ℤ) / (2 * Real.pi)) : ℝ) : ℂ) *
      Complex.log (chartAt ℂ p z - chartAt ℂ p p) := by
    rw [endCoordinate]
    push_cast
    ring
  rw [h, re_ofReal_mul, log_re]

theorem contMDiffAt_re_endCoordinate [IsManifold 𝓘(ℂ) ω v.Domain] {p : v.Domain} (ε : ℤˣ)
    {z : v.Domain} (hz : z ∈ (chartAt ℂ p).source) (hzp : z ≠ p) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => (endCoordinate v p ε z).re) z := by
  have h0 : chartAt ℂ p z - chartAt ℂ p p ≠ 0 := fun h =>
    hzp ((chartAt ℂ p).injOn hz (mem_chart_source ℂ p) (sub_eq_zero.1 h))
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ p) z :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hz
  have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => -((ε : ℤ) / (2 * Real.pi)) *
      Real.log ‖w - chartAt ℂ p p‖) (chartAt ℂ p z) :=
    contDiffAt_const.mul (((contDiffAt_norm ℝ h0).comp (chartAt ℂ p z)
      (contDiffAt_id.sub contDiffAt_const)).log (norm_ne_zero_iff.2 h0))
  exact (h2.contMDiffAt.comp z h1).congr_of_eventuallyEq
    (.of_forall fun z => re_endCoordinate p ε z)

variable (v σ a) in
/-- **Heights exist.** -/
theorem exists_isHeight [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] :
    ∃ H, IsHeight v σ a H := by
  classical
  have hf (p : v.Domain) : ∃ f : SmoothBumpFunction 𝓘(ℝ, ℂ) p,
      tsupport f ⊆ ((v.punctures.erase p : Finset v.Domain) : Set v.Domain)ᶜ := by
    have h := (v.punctures.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (show p ∈ ((v.punctures.erase p : Finset v.Domain) : Set v.Domain)ᶜ by simp)
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) p).mem_iff.1 h
    exact ⟨f, hf⟩
  choose f hf using hf
  refine ⟨fun z => ∑ p ∈ v.punctures, f p z * (a p * (endCoordinate v p (σ p) z).re),
    fun z hz => (contMDiffAt_finsetSum fun p hp => ?_).contMDiffWithinAt, fun p hp => ?_⟩
  · by_cases h : z ∈ tsupport (f p)
    · exact (f p).contMDiffAt.mul (contMDiffAt_const.mul (contMDiffAt_re_endCoordinate (σ p)
        ((f p).tsupport_subset_chartAt_source h) fun e => hz (e ▸ hp)))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
  · have h : ∀ᶠ z in 𝓝 p, ∀ q ∈ v.punctures, q ≠ p → f q z = 0 :=
      (eventually_all_finset _).2 fun q _ => by
        by_cases hq : q = p
        · exact .of_forall fun z h => absurd hq h
        · have h1 : p ∉ tsupport (f q) := fun h => hf q h (by simpa using ⟨hp, Ne.symm hq⟩)
          exact (notMem_tsupport_iff_eventuallyEq.1 h1).mono fun z hz _ => hz
    refine nhdsWithin_le_nhds ?_
    filter_upwards [h, (f p).eventuallyEq_one] with z h1 h2
    rw [Finset.sum_eq_single_of_mem p hp fun q hq hqp => by rw [h1 q hq hqp, zero_mul], h2,
      Pi.one_apply, one_mul]

/-- The logarithm of the norm has the real part of the derivative of the logarithm. -/
theorem hasFDerivAt_log_norm {w : ℂ} (hw : w ≠ 0) :
    HasFDerivAt (fun z : ℂ => Real.log ‖z‖) (reCLM ∘L (w⁻¹ • ContinuousLinearMap.id ℝ ℂ)) w := by
  have hw' : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  set c : ℂ := ‖w‖ / w with hc
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_div, norm_real, norm_norm, div_self (by simpa using hw)]
  have hcw : c * w = ‖w‖ := div_mul_cancel₀ _ hw
  have h1 : HasFDerivAt (fun z : ℂ => c * z) (c • ContinuousLinearMap.id ℝ ℂ) w :=
    (hasFDerivAt_id w).const_mul c
  have h2 := (hasStrictFDerivAt_log_real (x := c * w) (by
    rw [hcw, ofReal_mem_slitPlane]
    simpa using hw)).hasFDerivAt
  have h3 := (reCLM.hasFDerivAt.comp w (h2.comp w h1))
  refine (h3.congr_of_eventuallyEq (.of_forall fun z => ?_)).congr_fderiv ?_
  · simp [log_re, hc1]
  · have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc1]; exact one_ne_zero)
    ext z
    have h4 : (c * w)⁻¹ * (c * z) = w⁻¹ * z := by field_simp
    exact congrArg re h4

variable [IsManifold 𝓘(ℂ) ω v.Domain] {p z : v.Domain}

theorem endCoordinateDeriv_I_mul (ε : ℤˣ) (hz : z ∈ (chartAt ℂ p).source) (w : ℂ) :
    endCoordinateDeriv v p ε z (I * w) = I * endCoordinateDeriv v p ε z w := by
  let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) z
  have h : D (I * w) = I * D w := HeegaardFloer.ModuliTransport.mfderiv_real_smul_I
    (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ p) hz) w
  change _ * D (I * w) = I * (_ * D w)
  rw [h, mul_left_comm]

theorem hasMFDerivAt_re_endCoordinate (ε : ℤˣ) (hz : z ∈ (chartAt ℂ p).source) (hzp : z ≠ p) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (endCoordinate v p ε z).re) z
      (reCLM ∘L endCoordinateDeriv v p ε z) := by
  have h0 : chartAt ℂ p z - chartAt ℂ p p ≠ 0 := fun h =>
    hzp ((chartAt ℂ p).injOn hz (mem_chart_source ℂ p) (sub_eq_zero.1 h))
  have h1 := (mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ p) hz).hasMFDerivAt
  have h2 := ((hasFDerivAt_log_norm h0).comp (chartAt ℂ p z)
    ((hasFDerivAt_id (chartAt ℂ p z)).sub_const (chartAt ℂ p p))).const_mul
      (-((ε : ℤ) / (2 * Real.pi)) : ℝ)
  refine ((h2.hasMFDerivAt.comp z h1).congr_of_eventuallyEq
    (.of_forall fun z => re_endCoordinate p ε z)).congr_mfderiv ?_
  let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) z
  refine ContinuousLinearMap.ext fun w => ?_
  change -((ε : ℤ) / (2 * Real.pi)) * ((chartAt ℂ p z - chartAt ℂ p p)⁻¹ * D w).re =
    (-(((ε : ℤ) : ℂ) / (2 * Real.pi)) * (chartAt ℂ p z - chartAt ℂ p p)⁻¹ * D w).re
  rw [mul_assoc, ← re_ofReal_mul]
  push_cast
  rfl

omit [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- Punctured neighbourhoods of a puncture have no puncture. -/
theorem eventually_mem_interior [T1Space v.Domain] (p : v.Domain) :
    ∀ᶠ z in 𝓝[≠] p, z ∈ v.interior := by
  have h := ((v.punctures.finite_toSet.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl
    |>.mem_nhds fun h => h.2 rfl)
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with z hz hzp h
  exact hz ⟨h, hzp⟩

/-- Near a puncture the operator takes the height to its slope, up to full turns. -/
theorem IsHeight.eventually_surfaceOperator [T1Space v.Domain] (hH : IsHeight v σ a H)
    {l : v.Domain → ℤ} {X : v.Domain → ℂ} (hX : IsSurfaceField v σ l X) (hp : p ∈ v.punctures) :
    ∀ᶠ z in 𝓝[≠] p, surfaceOperator v X 0 (fun z => (H z : ℂ)) z =
      a p * conj (endTurn v p (σ p) (l p) z) := by
  have h1 := eventually_eventually_nhdsWithin.2 (hH.eventually_eq p hp)
  filter_upwards [h1, hX.eventually_eq p hp, self_mem_nhdsWithin, eventually_mem_interior p,
    nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with
    z h1 h2 hzp hzi hz
  rw [isOpen_compl_singleton.nhdsWithin_eq hzp] at h1
  let E := endCoordinateDeriv v p (σ p) z
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (H z : ℂ)) z
      ((a p • ofRealCLM) ∘L reCLM ∘L E) := by
    refine ((a p • ofRealCLM).hasFDerivAt.hasMFDerivAt.comp z
      (hasMFDerivAt_re_endCoordinate (σ p) hz hzp)).congr_of_eventuallyEq (h1.mono fun y hy => ?_)
    simp [hy]
  have hzi' : z ∉ v.punctures := hzi
  have h4 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (H z : ℂ)) z) =
      (a p • ofRealCLM) ∘L reCLM ∘L E := h3.mfderiv
  simp only [surfaceOperator, if_neg hzi', h4]
  change a p • ((E (X z)).re : ℂ) + I * (a p • ((E (I * X z)).re : ℂ)) + 0 = _
  rw [show E (I * X z) = I * E (X z) from endCoordinateDeriv_I_mul _ hz _, ← h2]
  change _ = a p * conj (E (X z))
  apply Complex.ext <;> simp

end FarFloer.Taubes
