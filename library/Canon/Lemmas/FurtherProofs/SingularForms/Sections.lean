/-
Functions on the complement of a link as sections over a manifold above it.
-/
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform
import Canon.Lemmas.FurtherProofs.SingularForms.Basic

/-!
# Sections over the complement of a link

Functions on an open part of the three-sphere which are smooth there give smooth functions on a
manifold above it, whose derivatives along the orthonormal frame are combinations of those along the
left-invariant frame.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.contMDiffAt_comp`,
  `FurtherProofs.InstantonKnot.IsReading.frameDeriv_comp`: functions.
* `FurtherProofs.InstantonKnot.IsReading.isSmoothAt_comp`,
  `FurtherProofs.InstantonKnot.IsReading.deriv_comp`: sections.
* `FurtherProofs.InstantonKnot.IsReading.isSmoothAt_readForm`: one-forms.
* `FurtherProofs.InstantonKnot.IsReading.gaugeTransform_readForm`: gauge transformations.
-/

open scoped Manifold ContDiff Quaternion
open SingularInstanton Manifold Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot.IsReading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]} {y : N}

section Functions

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℍ[ℝ] → W}

/-- The extension of a smooth function which is constant along rays is smooth. -/
theorem contDiffAt_radial (h : IsReading V G A₀ R F p) (hf : SmoothOn f V) (hy : p y ∈ V) :
    ContDiffAt ℝ ∞ (fun x => f (‖x‖⁻¹ • x)) (p y) := by
  have h1 : p y ∈ {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V} := by simpa [h.norm_eq_one y] using hy
  exact (hf _ h1).contDiffAt (h.isOpen.mem_nhds h1)

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- A function on the manifold as the composition with an extension. -/
private theorem comp_eq (h : IsReading V G A₀ R F p) (f : ℍ[ℝ] → W) :
    f ∘ p = (fun x => f (‖x‖⁻¹ • x)) ∘ p := funext fun z => by simp [h.norm_eq_one z]

/-- Smooth functions give smooth functions on the manifold. -/
theorem contMDiffAt_comp (h : IsReading V G A₀ R F p) (hf : SmoothOn f V) (hy : p y ∈ V) :
    ContMDiffAt I 𝓘(ℝ, W) ∞ (f ∘ p) y := by
  rw [h.comp_eq f]
  exact (h.contDiffAt_radial hf hy).comp_contMDiffAt h.contMDiff.contMDiffAt

/-- **The derivatives along the orthonormal frame.** -/
theorem frameDeriv_comp (h : IsReading V G A₀ R F p) (hf : SmoothOn f V) (hy : p y ∈ V)
    (i : Fin 3) : Manifold.frameDeriv T.frame i (f ∘ p) y =
      ∑ a, R (p y) i a • SingularInstanton.frameDeriv a f (p y) := by
  have h1 := (h.contDiffAt_radial hf hy).differentiableAt (by simp)
  rw [h.comp_eq f, Manifold.frameDeriv, mfderiv_comp y h1.mdifferentiableAt
    (h.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    h.mfderiv_frame i hy, mfderiv_eq_fderiv]
  refine (map_sum (fderiv ℝ (fun x => f (‖x‖⁻¹ • x)) (p y)) _ _).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  rw [map_smul, ← frameDeriv_radial a f (h.norm_eq_one y),
    frameDeriv_eq_of_hasFDerivAt a h1.hasFDerivAt]

end Functions

variable {g : ℍ[ℝ] → ℍ[ℝ]} {b : Form}

/-- **Smooth functions are smooth sections.** -/
theorem isSmoothAt_comp (h : IsReading V G A₀ R F p) (hg : SmoothOn g V) (hy : p y ∈ V) :
    F.IsSmoothAt (g ∘ p) y := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  refine (MetricBundle.isSmoothAt_iff hk).2 ((h.contMDiffAt_comp hg hy).congr_of_eventuallyEq ?_)
  filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.2.1 _

/-- **The covariant derivative of a function.** -/
theorem deriv_comp (h : IsReading V G A₀ R F p) (hg : SmoothOn g V) (hy : p y ∈ V) (i : Fin 3) :
    F.deriv i (g ∘ p) y = ∑ a, R (p y) i a • covDeriv A₀ g a (p y) := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  have h2 := MetricBundle.turn_deriv hk (h.isSmoothAt_comp hg hy).isDiffAt i
  have h3 : F.read k (g ∘ p) =ᶠ[𝓝 y] g ∘ p := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.2.1 _
  rw [(h1 y hk).2.2.1, F.form_apply, (h1 y hk).2.2.2, h3.eq_of_nhds] at h2
  have h4 : Manifold.frameDeriv T.frame i (F.read k (g ∘ p)) y =
      Manifold.frameDeriv T.frame i (g ∘ p) y :=
    congrArg (fun L : TangentSpace I y →L[ℝ] ℍ[ℝ] => L (T.frame i y)) h3.mfderiv_eq
  rw [h2, h4, h.frameDeriv_comp hg hy, Function.comp_apply, Ring.lie_def, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by
    rw [covDeriv, Ring.lie_def, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm]

/-- **Smooth one-forms.** -/
theorem isSmoothAt_readForm [CompleteSpace E] (h : IsReading V G A₀ R F p)
    (hb : ∀ a, SmoothOn (b a) V) (hy : p y ∈ V) : F.forms.IsSmoothAt (readForm R p b) y := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  have h2 (i : Fin 3) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => ∑ a, R (p z) i a • b a (p z)) y :=
    contMDiffAt_finsetSum fun a _ => (h.contMDiffAt_comp (h.smoothOn i a) hy).smul
      (h.contMDiffAt_comp (hb a) hy)
  have h3 := (PiLp.contDiff_toLp (p := 2) (n := ∞)).contMDiff.contMDiffAt.comp y
    (contMDiffAt_pi_space.2 h2)
  refine (MetricBundle.isSmoothAt_iff hk).2 (h3.congr_of_eventuallyEq ?_)
  filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz
  refine PiLp.ext fun i => (F.forms_turn_apply k z _ i).trans ?_
  simp [(h1 z hz).2.1, (h1 z hz).2.2.1, Matrix.one_apply, readForm]

/-- **Gauge transformations.** -/
theorem gaugeTransform_readForm (h : IsReading V G A₀ R F p) (hg : g ∈ gaugeGroup V)
    (hy : p y ∈ V) : F.gaugeTransform (g ∘ p) (readForm R p b) y =
      readForm R p (gaugeTransform g (A₀ + b) - A₀) y := by
  have h0 : g (p y) ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 _ hy])
  refine PiLp.ext fun i => ?_
  rw [QuaternionBundle.gaugeTransform_apply, h.deriv_comp hg.1 hy]
  simp only [readForm, Function.comp_apply, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (gaugeTransform g (A₀ + b) - A₀) a (p y) =
      (g (p y))⁻¹ * b a (p y) * g (p y) + (g (p y))⁻¹ * covDeriv A₀ g a (p y) := by
    show (g (p y))⁻¹ * (A₀ a (p y) + b a (p y)) * g (p y) +
      (g (p y))⁻¹ * SingularInstanton.frameDeriv a g (p y) - A₀ a (p y) = _
    rw [covDeriv, Ring.lie_def, mul_add, mul_add, mul_sub, inv_mul_cancel_left₀ h0, add_mul,
      mul_assoc _ (A₀ a (p y))]
    abel
  rw [h1, smul_add, mul_smul_comm, smul_mul_assoc, mul_smul_comm]

end FurtherProofs.InstantonKnot.IsReading
