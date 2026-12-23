/-
Submersions of closed manifolds to the circle are fibre bundles.
-/
import Canon.Lemmas.CircleFibration.AngularSpeed
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.ForwardField

/-!
# Submersions to the circle

The flow of a field along which a submersion of a closed manifold to the circle turns at unit speed
carries fibres to fibres, so the submersion is a fibre bundle.

## Main results

* `FurtherProofs.ContactClass.angularSpeed_eq_im`: the speed at which a map to the circle turns.
* `FurtherProofs.ContactClass.exists_trivialization_of_submersion`: the bundle.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The speed at which a map to the circle turns along a vector is the part of its differential
along the circle. -/
theorem angularSpeed_eq_im {f : M → Circle} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (f y : ℂ)) x) (v : TangentSpace I x) :
    Circle.angularSpeed I f x v =
      (conj (f x : ℂ) * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => (f y : ℂ)) x v)).im := by
  have h1 := mfderiv_comp_apply x Complex.reCLM.mdifferentiableAt hf v
  have h2 := mfderiv_comp_apply x Complex.imCLM.mdifferentiableAt hf v
  rw [Complex.reCLM.mfderiv_eq] at h1
  rw [Complex.imCLM.mfderiv_eq] at h2
  have h1' : Circle.realDifferential I (fun y => (f y : ℂ).re) x v =
      (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => (f y : ℂ)) x v).re := h1
  have h2' : Circle.realDifferential I (fun y => (f y : ℂ).im) x v =
      (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => (f y : ℂ)) x v).im := h2
  show (f x : ℂ).re * Circle.realDifferential I (fun y => (f y : ℂ).im) x v -
    (f x : ℂ).im * Circle.realDifferential I (fun y => (f y : ℂ).re) x v = _
  rw [h1', h2', Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M] [I.Boundaryless]

/-- **A submersion of a closed manifold to the circle** is a fibre bundle. -/
theorem exists_trivialization_of_submersion {f : M → Circle}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    (hreg : ∀ x, mfderiv I 𝓘(ℝ, ℂ) (fun y => (f y : ℂ)) x ≠ 0) (b : Circle) :
    ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet := by
  obtain ⟨Y, hY, hpos⟩ := exists_forwardField hf (fun y => Circle.norm_coe _) hreg
  have hpos' : ∀ x, 0 < Circle.angularSpeed I f x (Y x) := fun x => by
    rw [angularSpeed_eq_im ((hf x).mdifferentiableAt (by simp))]
    exact hpos x
  have hw : ContMDiff I I.tangent ∞ (fun x =>
      (⟨x, (Circle.angularSpeed I f x (Y x))⁻¹ • Y x⟩ : TangentBundle I M)) :=
    ((Circle.contMDiff_angularSpeed hf hY).inv₀ fun x => (hpos' x).ne').smul_section hY
  obtain ⟨Θ, hΘ, hΘ0, hΘi, hΘadd, -⟩ := Manifold.exists_contMDiff_flow hw isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  refine Knot.Milnor.exists_trivialization_of_equivariant Θ hΘ.continuous hΘ0 hΘadd
    (continuous_induced_rng.2 hf.continuous) (k := 1) one_ne_zero (fun t x => ?_) b
  rw [one_mul, Circle.apply_eq_exp_mul_of_angularSpeed_eq_one (hf.of_le (by simp)) (fun x =>
    (Circle.angularSpeed_smul f x _ (show E from Y x)).trans (inv_mul_cancel₀ (hpos' x).ne'))
    (hΘi x) t, hΘ0]

end FurtherProofs.ContactClass
