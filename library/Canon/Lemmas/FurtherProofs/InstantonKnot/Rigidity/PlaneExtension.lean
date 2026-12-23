/-
Gauge transformations of the affine charts of the projective plane.
-/
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Latitude
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.OuterExtension

/-!
# Gauge transformations of the affine charts

The affine charts of the projective plane are diffeomorphic to a Euclidean space, so every point of
one is the beginning of a tube which goes to infinity.

## Main result

* `FurtherProofs.InstantonKnot.hasOuterExtension_latitudeFrame`: gauge transformations extend from
  small holes.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Gauge transformations extend from small holes** in the affine charts of the projective
plane. -/
theorem hasOuterExtension_latitudeFrame {k : Fin 3} {p : latitudeFrame.piece (some k)} :
    PropertyP.HasOuterExtension (𝓡 4)
      (1 : TrivialGroup (latitudeFrame.piece (some k)) → ℍ[ℝ]) p := by
  let L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    .ofFinrankEq (by simp)
  let c := L (ProjectivePlane.chartFun k p)
  have h1 (y : latitudeFrame.piece (some k)) : (y : ProjectivePlane) ∈ ProjectivePlane.affine k :=
    y.2
  have h2 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      fun y : latitudeFrame.piece (some k) => L (ProjectivePlane.chartFun k y) - c := fun y =>
    contMDiffAt_subtype_iff.2 ((L.contDiff.contMDiff.contMDiffAt.comp (y : ProjectivePlane)
      (ProjectivePlane.contMDiffAt_chartFun (h1 y))).sub contMDiffAt_const)
  have h3 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4) ∞
      fun z => (⟨ProjectivePlane.chartInv k (L.symm (z + c)),
        ProjectivePlane.chartInv_mem_affine k _⟩ : latitudeFrame.piece (some k)) :=
    contMDiff_opens_iff.2 ((ProjectivePlane.contMDiff_chartInv k).comp
      (L.symm.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff)
  let j : latitudeFrame.piece (some k) ≃ₜ ℝ × EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y => L (ProjectivePlane.chartFun k y) - c
      invFun := fun z => ⟨ProjectivePlane.chartInv k (L.symm (z + c)),
        ProjectivePlane.chartInv_mem_affine k _⟩
      left_inv := fun y => Subtype.ext (by simp [ProjectivePlane.chartInv_chartFun (h1 y)])
      right_inv := fun z => by simp [ProjectivePlane.chartFun_chartInv]
      continuous_toFun := h2.continuous
      continuous_invFun := h3.continuous }
  have h4 : PropertyP.IsTube (𝓡 4) (TrivialGroup (latitudeFrame.piece (some k)))
      j.toOpenPartialHomeomorph :=
    { contMDiffOn := h2.contMDiffOn
      contMDiffOn_symm := h3.contMDiffOn
      subset_target := subset_univ _
      isClosed := fun r _ _ => j.symm.isClosedMap _ ((isClosed_le continuous_const
        continuous_fst).inter (isClosed_le continuous_snd.norm continuous_const))
      eq_one_of_smul_mem := fun g _ _ _ => Subsingleton.elim g 1 }
  have h5 := h4.hasOuterExtension (isTwist_trivialGroup (latitudeFrame.gaugeFrame (some k)))
  have h6 : j.toOpenPartialHomeomorph.symm 0 = p := j.symm_apply_eq.2 (sub_self c).symm
  rwa [h6] at h5

end FurtherProofs.InstantonKnot
