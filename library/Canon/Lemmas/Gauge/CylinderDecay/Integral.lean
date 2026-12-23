/-
Integrals of compactly supported functions on coordinate three-space.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integrals of compactly supported functions on an open set of coordinate three-space

A function which is smooth on an open set and is multiplied by a smooth function with compact
support in that set is smooth and integrable on the whole space; partial derivatives of compactly
supported functions have vanishing integral.

## Main results

* `Gauge.CylinderDecay.contDiff_mul_of_tsupport_subset`: extension by a cut-off function.
* `Gauge.CylinderDecay.integral_pd_eq_zero`: the integral of a partial derivative vanishes.
* `Gauge.CylinderDecay.integral_mul_pd`: integration by parts.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory Function

noncomputable section

namespace Gauge.CylinderDecay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set Coord}

/-- A function with support in an open set on which it is smooth is smooth. -/
theorem contDiff_of_tsupport_subset (hs : IsOpen s) {f : Coord → V} (hf : ContDiffOn ℝ ∞ f s)
    (h : tsupport f ⊆ s) : ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ s
  · exact hf.contDiffAt (hs.mem_nhds hx)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 fun hx' => hx (h hx'))

/-- A cut-off function times a function smooth on the open set containing its support is smooth. -/
theorem contDiff_smul_of_tsupport_subset (hs : IsOpen s) {φ : Coord → ℝ} {f : Coord → V}
    (hφ : ContDiff ℝ ∞ φ) (hf : ContDiffOn ℝ ∞ f s) (h : tsupport φ ⊆ s) :
    ContDiff ℝ ∞ fun x => φ x • f x :=
  contDiff_of_tsupport_subset hs (hφ.contDiffOn.smul hf)
    ((tsupport_smul_subset_left φ f).trans h)

/-- A cut-off function times a real function smooth on the open set containing its support is
smooth. -/
theorem contDiff_mul_of_tsupport_subset (hs : IsOpen s) {φ f : Coord → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hf : ContDiffOn ℝ ∞ f s) (h : tsupport φ ⊆ s) :
    ContDiff ℝ ∞ fun x => φ x * f x :=
  contDiff_smul_of_tsupport_subset hs hφ hf h

/-- A compactly supported cut-off function times a function continuous on the open set containing
its support is continuous. -/
theorem continuous_mul_of_tsupport_subset (hs : IsOpen s) {φ f : Coord → ℝ}
    (hφ : Continuous φ) (hf : ContinuousOn f s) (h : tsupport φ ⊆ s) :
    Continuous fun x => φ x * f x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ s
  · exact (hφ.continuousAt).mul (hf.continuousAt (hs.mem_nhds hx))
  · have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hx' => hx (h hx')
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [h0] with y hy
    simp [hy]

/-- A compactly supported cut-off function times a function continuous on the open set containing
its support is integrable. -/
theorem integrable_mul_of_tsupport_subset (hs : IsOpen s) {φ f : Coord → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hf : ContinuousOn f s)
    (h : tsupport φ ⊆ s) : Integrable fun x => φ x * f x :=
  (continuous_mul_of_tsupport_subset hs hφ hf h).integrable_of_hasCompactSupport hc.mul_right

/-- Partial derivatives vanish outside the support. -/
theorem pd_eq_zero_of_notMem_tsupport {f : Coord → V} {x : Coord} (hx : x ∉ tsupport f)
    (i : Fin 3) : pd i f x = 0 := by
  rw [pd_congr (notMem_tsupport_iff_eventuallyEq.1 hx) i]
  simp [pd]

/-- The support of a partial derivative lies in that of the function. -/
theorem tsupport_pd_subset (f : Coord → V) (i : Fin 3) : tsupport (pd i f) ⊆ tsupport f :=
  closure_minimal (fun x hx => by
    by_contra h
    exact hx (pd_eq_zero_of_notMem_tsupport h i)) (isClosed_tsupport f)

/-- A partial derivative of a smooth function is smooth. -/
theorem contDiff_pd {f : Coord → V} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (pd i f) :=
  contDiffOn_univ.1 (contDiffOn_pd isOpen_univ hf.contDiffOn i)

/-- The integral of a partial derivative of a compactly supported smooth function vanishes. -/
theorem integral_pd_eq_zero {f : Coord → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i : Fin 3) : ∫ x, pd i f x = 0 := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hi : Integrable (fun x => fderiv ℝ f x (Pi.single i 1)) :=
    (contDiff_pd hf i).continuous.integrable_of_hasCompactSupport
      (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_pd_subset f i))
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := fun _ : Coord => (1 : ℝ)) (g := f) (v := (Pi.single i 1 : Coord))
    (by simp) (by simpa using hi)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hd x)
  simpa [pd] using h

/-- Integration by parts on coordinate three-space for real functions, one of compact support. -/
theorem integral_mul_pd (hs : IsOpen s) {φ f : Coord → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hf : ContDiffOn ℝ ∞ f s) (h : tsupport φ ⊆ s) (i : Fin 3) :
    ∫ x, φ x * pd i f x = -∫ x, pd i φ x * f x := by
  have hp : ∀ x, pd i (fun y => φ y * f y) x = pd i φ x * f x + φ x * pd i f x := by
    intro x
    by_cases hx : x ∈ s
    · exact pd_smul (hφ.differentiable (by simp) x) (differentiableAt_of_contDiffOn hs hf hx) i
    · have hx' : x ∉ tsupport φ := fun hx' => hx (h hx')
      rw [pd_eq_zero_of_notMem_tsupport hx' i, image_eq_zero_of_notMem_tsupport hx',
        pd_eq_zero_of_notMem_tsupport fun hm => hx' (tsupport_mul_subset_left hm)]
      simp
  have h0 := integral_pd_eq_zero (contDiff_mul_of_tsupport_subset hs hφ hf h) hc.mul_right i
  simp only [hp] at h0
  rw [integral_add] at h0
  · linarith
  · exact integrable_mul_of_tsupport_subset hs (contDiff_pd hφ i).continuous
      (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_pd_subset φ i)) hf.continuousOn
      ((tsupport_pd_subset φ i).trans h)
  · exact integrable_mul_of_tsupport_subset hs hφ.continuous hc
      (contDiffOn_pd hs hf i).continuousOn h

/-- The integral over a set of a function that is not negative grows with the set. -/
theorem setIntegral_le_of_subset {f : Coord → ℝ} {A B : Set Coord} (hA : A ⊆ B)
    (hB : IsCompact B) (hBs : B ⊆ s) (hf : ContinuousOn f s) (h0 : ∀ x, 0 ≤ f x) :
    ∫ x in A, f x ≤ ∫ x in B, f x :=
  setIntegral_mono_set (hf.mono hBs |>.integrableOn_compact hB)
    (Eventually.of_forall h0) hA.eventuallyLE

/-- The integral over a compact set of a function that is not negative is at most its integral
against a cut-off function that is one on the set. -/
theorem setIntegral_le_integral_mul (hs : IsOpen s) {φ f : Coord → ℝ} {K : Set Coord}
    (hK : IsCompact K) (hφ : Continuous φ) (hc : HasCompactSupport φ) (h : tsupport φ ⊆ s)
    (h1 : ∀ x ∈ K, φ x = 1) (hφ0 : ∀ x, 0 ≤ φ x) (hf : ContinuousOn f s) (h0 : ∀ x, 0 ≤ f x) :
    ∫ x in K, f x ≤ ∫ x, φ x * f x := by
  rw [setIntegral_congr_fun hK.measurableSet
    (g := fun x => φ x * f x) fun x hx => by simp [h1 x hx]]
  exact setIntegral_le_integral (integrable_mul_of_tsupport_subset hs hφ hc hf h)
    (Eventually.of_forall fun x => mul_nonneg (hφ0 x) (h0 x))

/-- The integral against a cut-off function with values at most one is at most the integral over a
compact set containing its support. -/
theorem integral_mul_le_setIntegral (hs : IsOpen s) {φ f : Coord → ℝ} {K : Set Coord}
    (hK : IsCompact K) (hKs : K ⊆ s) (hφ : Continuous φ) (h : tsupport φ ⊆ K)
    (hφ1 : ∀ x, φ x ≤ 1) (hf : ContinuousOn f s) (h0 : ∀ x, 0 ≤ f x) :
    ∫ x, φ x * f x ≤ ∫ x in K, f x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (f := fun x => φ x * f x)
    fun x hx => by simp [image_eq_zero_of_notMem_tsupport fun hx' => hx (h hx')]]
  refine setIntegral_mono_on ?_ ((hf.mono hKs).integrableOn_compact hK) hK.measurableSet
    fun x _ => mul_le_of_le_one_left (h0 x) (hφ1 x)
  exact (integrable_mul_of_tsupport_subset hs hφ
    (hK.of_isClosed_subset (isClosed_tsupport φ) h) hf (h.trans hKs)).integrableOn

end Gauge.CylinderDecay

end
