/-
The complex volume form of ℂ³ is real on ℝ³.
-/
import Canon.Lemmas.BareCurves.VolumePhase
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatPair

/-!
# The complex volume form of `ℂ³`

The determinant of real vectors is real.

## Main result

* `SkeinCount.FlatPair.exists_isRealVolumeForm_space`: a complex volume form that is real on `ℝ³`.
-/

open BareCurves Manifold Set SkeinsOnBranes.Flat
open scoped ContDiff

namespace SkeinCount.FlatPair

/-- The derivative of the inclusion of `ℝ³`. -/
theorem mfderiv_space (m : thickening univ) :
    mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) space m = real := by
  have h := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓘(ℝ, Fin 3 → ℂ)) m (g := real)
    (f := (Subtype.val : thickening univ → EuclideanSpace ℝ (Fin 3)))
    real.differentiableAt.mdifferentiableAt
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  rw [mfderiv_opens_subtype_val, mfderiv_eq_fderiv, real.fderiv] at h
  exact h

/-- **The complex volume form of `ℂ³`** is real on `ℝ³`. -/
theorem exists_isRealVolumeForm_space : ∃ Ω, IsRealVolumeForm complexStructure space Ω := by
  refine exists_isRealVolumeForm_of_im_eq_zero (A := fun _ => .id ℝ _) (g := fun _ => 1)
    (fun a x ha => ?_) (fun x v => ?_) (fun x => Function.surjective_id) contMDiff_const
    (fun _ => one_ne_zero) fun m v => ?_
  · exact ((contMDiff_snd_tangentBundle_modelSpace (Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ)).contMDiffAt).comp x
      ha
  · exact mulI_apply v
  · have h (k) : threefoldDeriv space m (v k) = real (v k) := DFunLike.congr_fun (mfderiv_space m) _
    simp only [h]
    rw [one_mul, complexDet_apply]
    simp [real_apply]

end SkeinCount.FlatPair
