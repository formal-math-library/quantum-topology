/-
The two circle-valued functions on the closed manifold of a knot.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Manifold.Period
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The angular form of a composite

* `GaugeAnalysis.KnotClosure.angularForm_comp`: the angular form of a composite at a vector is that at
  the image of the vector.
* `GaugeAnalysis.KnotClosure.angularForm_neg_exp`: the angular form of `- exp (π i h)` is half the
  differential of `h`.
* `GaugeAnalysis.KnotClosure.angularForm_ne_zero_of_curve`: a function whose values along a curve turn
  with non-zero speed has non-zero angular form.
-/

open Set Filter Topology Real Function
open scoped Manifold ContDiff

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedAddCommGroup.toAddCommGroup NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace GaugeAnalysis.KnotClosure

section Angular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']

/-- The angular form of a composite at a vector is that at the image of the vector. -/
theorem angularForm_comp {f : N → N'} {F : N' → ℂ} {x : N}
    (hF : MDifferentiableAt I' 𝓘(ℝ, ℂ) F (f x)) (hf : MDifferentiableAt I I' f x)
    (v : TangentSpace I x) :
    Manifold.angularForm I (F ∘ f) x (fun _ => v) =
      Manifold.angularForm I' F (f x) (fun _ => mfderiv I I' f x v) := by
  exact congrArg (fun a : ℂ => (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (F (f x)) * a).im)
    (DFunLike.congr_fun (mfderiv_comp x hF hf) v)

/-- The angular form of `- exp (π i h)` is half the differential of `h`. -/
theorem angularForm_neg_exp {h : N → ℝ} {x : N} (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x)
    (v : TangentSpace I x) :
    Manifold.angularForm I (fun y => -(Circle.exp (π * h y) : ℂ)) x (fun _ => v) =
      (1 / 2) * mvfderiv I h x v := by
  set e : ℝ → ℂ := fun s => -(Circle.exp (π * s) : ℂ)
  have hd : HasDerivAt e (-(Circle.exp (π * h x) : ℂ) * ((π : ℂ) * Complex.I)) (h x) := by
    have h1 := (((hasDerivAt_id (h x)).const_mul π).ofReal_comp.mul_const Complex.I).cexp.neg
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp [e, Circle.coe_exp]
    · simp [Circle.coe_exp]
  have he : mvfderiv I (e ∘ h) x v =
      (mvfderiv I h x v) • (e (h x) * ((π : ℂ) * Complex.I)) := by
    refine (DFunLike.congr_fun (mfderiv_comp x hd.differentiableAt.mdifferentiableAt hh) v).trans ?_
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) e (h x) (mvfderiv I h x v) = _
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    rfl
  show (2 * π)⁻¹ * ((starRingEnd ℂ) (e (h x)) * mvfderiv I (e ∘ h) x v).im = _
  rw [he]
  have hn : (starRingEnd ℂ) (e (h x)) * e (h x) = 1 := by
    rw [mul_comm, Complex.mul_conj', show ‖e (h x)‖ = 1 from (norm_neg _).trans (Circle.norm_coe _)]
    norm_num
  rw [Complex.real_smul, show (starRingEnd ℂ) (e (h x)) *
      ((mvfderiv I h x v : ℂ) * (e (h x) * ((π : ℂ) * Complex.I))) =
      (mvfderiv I h x v : ℂ) * ((starRingEnd ℂ) (e (h x)) * e (h x)) * π * Complex.I by ring, hn]
  simp
  field_simp

/-- A function whose values along a curve turn with non-zero speed has non-zero angular form. -/
theorem angularForm_ne_zero_of_curve {F : N → ℂ} {γ : ℝ → N} {c : ℂ} (hc : ‖c‖ = 1)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0) (hF : MDifferentiableAt I 𝓘(ℝ, ℂ) F (γ 0))
    (h : F ∘ γ =ᶠ[𝓝 0] fun s => c * Circle.exp s) :
    Manifold.angularForm I F (γ 0) ≠ 0 := by
  intro h0
  have h1 := angularForm_comp hF hγ (1 : ℝ)
  rw [h0] at h1
  have h2 : Manifold.angularForm 𝓘(ℝ, ℝ) (F ∘ γ) 0 (fun _ => (1 : ℝ)) =
      (2 * π)⁻¹ * ((starRingEnd ℂ) c * (c * Complex.I)).im := by
    have hF0 : (F ∘ γ) 0 = c := by simpa using h.self_of_nhds
    have hd : HasDerivAt (fun s : ℝ => c * (Circle.exp s : ℂ)) (c * Complex.I) 0 := by
      have h1 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul c
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp [Circle.coe_exp]
      · simp
    have he : mvfderiv 𝓘(ℝ, ℝ) (F ∘ γ) 0 (1 : ℝ) = c * Complex.I := by
      show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (F ∘ γ) 0 (1 : ℝ) = _
      rw [mfderiv_eq_fderiv, h.fderiv_eq, hd.hasFDerivAt.fderiv]
      exact one_smul ℝ _
    show (2 * π)⁻¹ * ((starRingEnd ℂ) ((F ∘ γ) 0) *
      mvfderiv 𝓘(ℝ, ℝ) (F ∘ γ) 0 (1 : ℝ)).im = _
    rw [he, hF0]
  have h3 : (0 : ℝ) = (2 * π)⁻¹ * ((starRingEnd ℂ) c * (c * Complex.I)).im := h1.symm.trans h2
  rw [← mul_assoc, Complex.conj_mul', hc] at h3
  simp [Real.pi_ne_zero] at h3

end Angular

end GaugeAnalysis.KnotClosure

end
