/-
Preservation of a smooth orientation at one point: the condition on positive frames is the official
one.
-/
import Canon.Lemmas.Port.Compare.SmoothOrientation
import Canon.Lemmas.Port.Manifold.Orientation.Local

/-!
# Smooth orientations preserved at a point

`Port.ManifoldOrientation` is a field of orientations of the tangent spaces, locally constant in the
sense of positive frames, and `Port.PreservesOrientationAt` says that the differential of a map at
one point carries positive frames to positive frames.  On a manifold of finite dimension, with
boundary or corners, these are the official `Manifold.Orientation` and its `PreservesAt`: the two
types of orientations correspond one to one, tangent space by tangent space, and under this
correspondence the two conditions on a map at a point agree.

## Main results

* `Published3.Links.SmoothOrientation.orientationEquiv`: the two types of orientations correspond.
* `Published3.Links.SmoothOrientation.preservesOrientationAt_iff`: the two conditions agree.
-/

open Module
open scoped Manifold

noncomputable section

namespace Published3.Links.SmoothOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

variable (I M) in
/-- The orientations of a manifold in the sense of `Port` are the official ones: the same
orientation of each tangent space. -/
def orientationEquiv : Port.ManifoldOrientation I M ≃ Manifold.Orientation I M where
  toFun o :=
    { toFun := o.orient
      locally_const x := by
        filter_upwards [o.eventually_preserves x] with y hy
        exact (Port.preservesOrientation_self_iff_exists_linearEquiv (E := E) _ _ _).1 hy }
  invFun o := o.toPort
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corresponding orientations orient every tangent space in the same way. -/
@[simp] theorem orientationEquiv_toFun (o : Port.ManifoldOrientation I M) (x : M) :
    (orientationEquiv I M o).toFun x = o.orient x := rfl

/-- **Preservation of orientation at a point**: a map between oriented manifolds preserves
orientation at `x` in the sense of `Port` exactly when it does so in the official sense. -/
theorem preservesOrientationAt_iff (o : Port.ManifoldOrientation I M)
    (o' : Port.ManifoldOrientation J N) (f : M → N) (x : M) :
    Port.PreservesOrientationAt o o' f x ↔
      (orientationEquiv I M o).PreservesAt (orientationEquiv J N o') f x :=
  ((orientationEquiv I M o).preservesAt_iff_port (orientationEquiv J N o') f x).symm

end Published3.Links.SmoothOrientation
