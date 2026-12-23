/-
Spin-c structures of a frame and a vector field under diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Local
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialPath
import Canon.Lemmas.SeibergWitten.Pullback.Configuration

/-!
# The spin-c structure of a frame and a vector field is natural

A diffeomorphism of framed three-manifolds which carries a frame and a vector field without zeros to
others is an isomorphism of the spin-c structures which they give on the cylinders.  For the
direction of the field is the same on both sides, so spinors of length one turn the complex
structure into the same imaginary unit, and the isomorphism is their quotient.

## Main result

* `FurtherProofs.MonopoleKnot.exists_isIso_cylinderSpinors_of_diffeomorph`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {e' : Fin 3 → (y : Y') → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
  {u : (y : Y) → TangentSpace (𝓡 3) y} {u' : (y : Y') → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)) (h0 : ∀ y, u y ≠ 0)
  (hu' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun y => (⟨y, u' y⟩ : TangentBundle (𝓡 3) Y')) (h0' : ∀ y, u' y ≠ 0)

/-- **The spin-c structure of a frame and a field is natural.** -/
theorem exists_isIso_cylinderSpinors_of_diffeomorph (f : Y' ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y)
    (hf : ∀ i y, mfderiv (𝓡 3) (𝓡 3) f y (e' i y) = e i (f y))
    (hfu : ∀ y, mfderiv (𝓡 3) (𝓡 3) f y (u' y) = u (f y)) :
    ∃ g, (cylinderSpinors he' hu' h0').IsIso (cylinderSpinors he hu h0)
      ((OpenPartialHomeomorph.refl ℝ).prod f.toHomeomorph.toOpenPartialHomeomorph) g := by
  choose r hr hr1 using exists_toSpinor_eq he hu h0
  choose r' hr' hr1' using exists_toSpinor_eq he' hu' h0'
  have h1 (y : Y') : ∃ z : ℂ, star (r (f y) : ℍ[ℝ]) * r' y = z := by
    refine exists_star_mul_eq (SeibergWitten.imQ_re _) (hr (f y)) ?_
    rw [hr', SeibergWitten.direction_eq_of_diffeomorph (he := he) (fun x i => hf i x) hfu]
  choose g hg using h1
  have h2 (y : Y') : phase (g y) (toSpinor he hu h0 1 (f y)) = toSpinor he' hu' h0' 1 y := by
    rw [phase_apply, ← hg, hr1, hr1', Pi.one_apply, Pi.one_apply, one_mul, one_mul, ← mul_assoc,
      Unitary.mul_star_self_of_mem (r (f y)).2, one_mul]
  have h3 (y : Y) : ‖toSpinor he hu h0 1 y‖ = 1 := (norm_toSpinor he hu h0).trans norm_one
  have h4 : (sliceCover he' hu' h0').toMetricFrame.IsIdentification
      (sliceCover he hu h0).toMetricFrame f.toHomeomorph.toOpenPartialHomeomorph :=
    ⟨f.contMDiff.contMDiffOn, f.symm.contMDiff.contMDiffOn, fun i y _ => hf i y⟩
  refine ⟨fun p => g p.2, SpincBundle.isIso_of_forall h4.cylinder (fun p _ => ?_) fun p _ =>
    ⟨fun q => toSpinor he hu h0 1 q.2, ?_, .of_forall fun q => h3 q.2, ?_⟩⟩
  · have h5 := congrArg norm (h2 p.2)
    rwa [norm_phase, h3, one_mul, norm_toSpinor, Pi.one_apply, norm_one] at h5
  · exact MetricBundle.IsSmooth.contMDiffAt ((isSmooth_cylinder_toSpinor he hu h0 (Φ := 1)).2
      contMDiff_const) (MetricFrame.mem_source_index _ _)
  · have h5 : (cylinderSpinors he' hu' h0').plus.IsSmoothAt
        (fun q => toSpinor he' hu' h0' 1 q.2) p :=
      MetricBundle.IsSmooth.contMDiffAt ((isSmooth_cylinder_toSpinor he' hu' h0' (Φ := 1)).2
        contMDiff_const) (MetricFrame.mem_source_index _ _)
    exact h5.congr_of_eventuallyEq (.of_forall fun q => h2 q.2)

end FurtherProofs.MonopoleKnot
