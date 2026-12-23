import Canon.Lemmas.CircleFibration.TransversePair
import Canon.Lemmas.Links2.HalfSpaceTangent
import Canon.Published2.TransverseFibres
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Transverse pairs of maps to the circle

Two maps to the circle form a transverse pair in the sense of the proofs exactly if their fibres
over one are transverse.
-/

open Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.TransverseFibres

open Circle

attribute [local instance] finrank_real_complex_fact'

/-- The differential of the inclusion of the circle, read in the model vector space. -/
private def incl (z : Circle) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
  mvfderiv (𝓡 1) (fun w : Circle => (w : ℂ)) z

/-- The counterclockwise speed of a tangent vector of the circle. -/
private def speed (z : Circle) : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
  (z : ℂ).re • (Complex.imLm ∘ₗ (incl z).toLinearMap) -
    (z : ℂ).im • (Complex.reLm ∘ₗ (incl z).toLinearMap)

private theorem speed_apply (z : Circle) (v : EuclideanSpace ℝ (Fin 1)) :
    speed z v = (z : ℂ).re * (incl z v).im - (z : ℂ).im * (incl z v).re :=
  rfl

private theorem speed_injective (z : Circle) : Function.Injective (speed z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  refine injective_mvfderiv_subtypeVal_sphere (n := 1) (E := ℂ) (z : sphere (0 : ℂ) 1) ?_
  refine Eq.trans ?_ (map_zero (incl z)).symm
  have h : incl z v ∈ (ℝ ∙ (z : ℂ))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := 1) (E := ℂ) (z : sphere (0 : ℂ) 1)]
    exact ⟨v, rfl⟩
  have h' := Submodule.mem_orthogonal_singleton_iff_inner_right.1 h
  rw [speed_apply] at hv
  change incl z v = 0
  generalize incl z v = d at h' hv
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hz
  rw [Complex.inner] at h'
  simp at h'
  refine Complex.ext (Eq.trans ?_ Complex.zero_re.symm) (Eq.trans ?_ Complex.zero_im.symm)
  · linear_combination (-d.re) * hz + (z : ℂ).re * h' - (z : ℂ).im * hv
  · linear_combination (-d.im) * hz + (z : ℂ).im * h' + (z : ℂ).re * hv

private theorem speed_surjective (z : Circle) : Function.Surjective (speed z) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 (speed_injective z)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem contMDiff_iff {g : M → Circle} :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (g y : ℂ)) ↔ ContMDiff I (𝓡 1) ∞ g := by
  refine ⟨fun h x => ?_, fun h => (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp h⟩
  have e : g = (fun t : ℝ => g x * Circle.exp t) ∘
      (fun w : ℂ => (Complex.log ((g x : ℂ)⁻¹ * w)).im) ∘ fun y => (g y : ℂ) := by
    funext y
    have h := Circle.exp_arg ((g x)⁻¹ * g y)
    rw [Circle.coe_mul, Circle.coe_inv] at h
    simp only [Function.comp_apply, Complex.log_im, h, mul_inv_cancel_left]
  have h₁ : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.log ((g x : ℂ)⁻¹ * w)).im) (g x) := by
    have h₂ : ContDiffAt ℝ ∞ Complex.log ((g x : ℂ)⁻¹ * g x) :=
      (Complex.contDiffAt_log (by simp)).restrict_scalars ℝ
    exact Complex.imCLM.contDiff.contDiffAt.comp _
      (h₂.comp _ (contDiff_const.mul contDiff_id).contDiffAt)
  have h₃ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t : ℝ => g x * Circle.exp t :=
    contMDiff_const.mul contMDiff_circleExp
  rw [e]
  exact h₃.contMDiffAt.comp x (h₁.contMDiffAt.comp x (h x))

private theorem angularSpeed_eq {g : M → Circle} (hg : ContMDiff I (𝓡 1) ∞ g) (x : M) (X : E) :
    angularSpeed I g x X = speed (g x) (mfderiv I (𝓡 1) g x X) := by
  have hg' : MDifferentiableAt I (𝓡 1) g x := (hg x).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (g x) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1) (g x)).mdifferentiableAt one_ne_zero
  have hd := (hc.hasMFDerivAt.comp x hg'.hasMFDerivAt)
  have hr := (Complex.reCLM.hasMFDerivAt.comp x hd).mfderiv
  have hi := (Complex.imCLM.hasMFDerivAt.comp x hd).mfderiv
  have hr' : realDifferential I (fun y => (g y : ℂ).re) x X =
    (mvfderiv (𝓡 1) (fun w : Circle => (w : ℂ)) (g x) (mfderiv I (𝓡 1) g x X)).re :=
    congrArg (fun T : E →L[ℝ] ℝ => T X) hr
  have hi' : realDifferential I (fun y => (g y : ℂ).im) x X =
    (mvfderiv (𝓡 1) (fun w : Circle => (w : ℂ)) (g x) (mfderiv I (𝓡 1) g x X)).im :=
    congrArg (fun T : E →L[ℝ] ℝ => T X) hi
  rw [angularSpeed, hr', hi']
  rfl

private theorem angularSpeed_add (g : M → Circle) (x : M) (X Y : E) :
    angularSpeed I g x (X + Y) = angularSpeed I g x X + angularSpeed I g x Y := by
  rw [angularSpeed, map_add, map_add, angularSpeed, angularSpeed]
  ring

end

private theorem exists_speed {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] {f g : C(N, Circle)} (h : IsTransversePair f g) (x : N)
    (c : ℝ) : ∃ u : EuclideanSpace ℝ (Fin 3), ((𝓡∂ 3).IsBoundaryPoint x → u 0 = 0) ∧
      (f x = 1 → angularSpeed (𝓡∂ 3) f x u = c) ∧ (g x = 1 → angularSpeed (𝓡∂ 3) g x u = 0) := by
  by_cases hx : f x = 1
  · obtain ⟨X, hb, hp, h₀⟩ := h.exists_pos_left x hx
    refine ⟨(c / angularSpeed (𝓡∂ 3) f x X) • X, fun h => ?_, fun _ => ?_, fun h => ?_⟩
    · simp [hb h]
    · rw [angularSpeed_smul, div_mul_cancel₀ _ hp.ne']
    · rw [angularSpeed_smul, h₀ h, mul_zero]
  · refine ⟨0, fun _ => rfl, fun h => absurd h hx, fun _ => ?_⟩
    simpa using angularSpeed_smul (I := 𝓡∂ 3) g x 0 0

/-- Two maps to the circle form a transverse pair exactly if their fibres over one are
transverse. -/
theorem isTransversePair_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] {f g : C(N, Circle)} :
    IsTransversePair f g ↔ AreTransverseFibres (𝓡∂ 3) (𝓡 1) (𝓡 1) f g 1 1 := by
  simp only [AreTransverseFibres, ModelWithCorners.eventually_add_smul_mem_range_iff]
  constructor
  · intro h
    have hf := contMDiff_iff.1 h.contMDiff_left
    have hg := contMDiff_iff.1 h.contMDiff_right
    refine ⟨hf, hg, fun x v w => ?_⟩
    obtain ⟨u, hu, hu₁, hu₂⟩ := exists_speed h x (speed (f x) v)
    obtain ⟨u', hu', hu₁', hu₂'⟩ := exists_speed h.symm x (speed (g x) w)
    refine ⟨u + u', fun hx => ?_, fun hx => speed_injective (f x) ?_,
      fun hx => speed_injective (g x) ?_⟩
    · rw [PiLp.add_apply, hu hx, hu' hx, add_zero]
    · exact (angularSpeed_eq hf x _).symm.trans (by
        rw [angularSpeed_add, hu₁ hx, hu₂' hx, add_zero])
    · exact (angularSpeed_eq hg x _).symm.trans (by
        rw [angularSpeed_add, hu₂ hx, hu₁' hx, zero_add])
  · rintro ⟨hf, hg, h⟩
    refine ⟨contMDiff_iff.2 hf, contMDiff_iff.2 hg, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨v, hv⟩ := speed_surjective (f x) 1
      obtain ⟨u, hu, hu₁, hu₂⟩ := h x v 0
      refine ⟨u, hu, ?_, fun hx' => ?_⟩
      · rw [angularSpeed_eq hf, hu₁ hx, hv]
        exact one_pos
      · rw [angularSpeed_eq hg, hu₂ hx']
        exact map_zero _
    · obtain ⟨w, hw⟩ := speed_surjective (g x) 1
      obtain ⟨u, hu, hu₁, hu₂⟩ := h x 0 w
      refine ⟨u, hu, ?_, fun hx' => ?_⟩
      · rw [angularSpeed_eq hg, hu₂ hx, hw]
        exact one_pos
      · rw [angularSpeed_eq hf, hu₁ hx']
        exact map_zero _

end Published2.Links.TransverseFibres
