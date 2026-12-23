/-
Vector fields carried along partial diffeomorphisms.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Vector fields carried along partial diffeomorphisms

A partial diffeomorphism carries a smooth vector field on an open set to one.  The two manifolds
may have different models.

## Main results

* `FurtherProofs.InstantonKnot.contMDiffOn_push`: the field which is carried over is smooth.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {j : OpenPartialHomeomorph N M}

/-- The field on the target of `j` which is carried over from a field on the source. -/
def push (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (j : OpenPartialHomeomorph N M) (v : (x : N) → TangentSpace I' x) (y : M) :
    TangentSpace I y :=
  mfderiv I' I j (j.symm y) (v (j.symm y))

variable (hj : ContMDiffOn I' I ∞ j j.source) (hj' : ContMDiffOn I I' ∞ j.symm j.target)

include hj hj' in
/-- Fields which are carried over are smooth. -/
theorem contMDiffOn_push {v : (x : N) → TangentSpace I' x} {s : Set N}
    (hv : ContMDiffOn I' (I'.prod 𝓘(ℝ, E')) ∞ (fun x => (⟨x, v x⟩ : TangentBundle I' N)) s) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun y => (⟨y, push I I' j v y⟩ : TangentBundle I M))
      (j.target ∩ j.symm ⁻¹' s) := by
  refine ((hj.contMDiffOn_tangentMapWithin (m := ∞) (by simp) j.open_source.uniqueMDiffOn).comp
    (hv.comp (hj'.mono inter_subset_left) fun y hy => hy.2) fun y hy => j.map_target hy.1).congr
      fun y hy => ?_
  refine Bundle.TotalSpace.ext (j.right_inv hy.1).symm (heq_of_eq ?_)
  exact (congrArg (fun L : TangentSpace I' (j.symm y) →L[ℝ] TangentSpace I (j (j.symm y)) =>
    L (v (j.symm y))) (mfderivWithin_of_isOpen j.open_source (j.map_target hy.1))).symm

end FurtherProofs.InstantonKnot
