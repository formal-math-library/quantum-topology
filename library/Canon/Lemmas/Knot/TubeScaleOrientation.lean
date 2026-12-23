/-
Thinner tubes of a link keep their orientation.
-/
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit

/-!
# The orientation of a scaled tube

A tube of a link whose discs are dilated by a positive number preserves the orientation if the given
tube does.

## Main results

* `Knot.Tube.scale_preservesOrientation`: dilating the discs keeps the orientation of a tube.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot

/-- Dilating the discs by a positive number keeps the orientation of a tube. -/
theorem Tube.scale_preservesOrientation {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    {L : Link (𝓡 3) M n} {T : Tube L} {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) {c : ℝ} (hc : 0 < c) :
    (T.scale c hc.ne').PreservesOrientation o := by
  refine (Tube.preservesOrientation_iff_forall_exists _ o).2 fun i => ⟨0, ?_⟩
  set A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ ℂ)
  have hfun : (fun p : ℝ × ℂ => (p.1, (c : ℂ) * p.2)) = A := by
    funext p
    exact Prod.ext rfl Complex.real_smul.symm
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, (c : ℂ) * p.2)) A 0 := hfun ▸ A.hasFDerivAt
  refine Manifold.Orientation.PreservesAt.comp (g := T i)
    (f := fun p : ℝ × ℂ => (p.1, (c : ℂ) * p.2)) (hT i _) ?_
    ((T.contMDiff_self i).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [hd.fderiv]
  change 0 < LinearMap.det
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (c • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)))
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul, LinearMap.det_id,
    mul_one]
  exact pow_pos hc _

end Knot

