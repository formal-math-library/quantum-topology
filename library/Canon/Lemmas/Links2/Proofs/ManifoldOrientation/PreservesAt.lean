/-
Preservation of orientation at a point: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# Preservation of orientation at a point

`Canon.PreservesOrientationAt` says that the differential of a map at a point carries positive
frames to positive frames.  `Manifold.Orientation.PreservesAt` says that the differential is a
linear isomorphism under which the one orientation of the tangent space goes to the other.  The two
conditions agree for every map between oriented manifolds with corners and at every point, when the
orientations correspond under the bijection `Manifold.Orientation.otherEquiv`.

## Main results

* `Published2.Links.ManifoldOrientation.preservesOrientationAt_otherEquiv_iff`,
  `Published2.Links.ManifoldOrientation.preservesAt_otherEquiv_symm_iff`.
-/

open scoped Manifold

namespace Published2.Links.ManifoldOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- A map `f : M → N` preserves the official orientations `o` and `o'` at the point `x` exactly when
it satisfies `Canon.PreservesOrientationAt` there for the corresponding orientations.  This holds
for all maps, all points and all orientations of manifolds with corners. -/
theorem preservesOrientationAt_otherEquiv_iff (o : Manifold.Orientation I M)
    (o' : Manifold.Orientation J N) (f : M → N) (x : M) :
    Canon.PreservesOrientationAt (Manifold.Orientation.otherEquiv o)
      (Manifold.Orientation.otherEquiv o') f x ↔ o.PreservesAt o' f x :=
  (o.preservesAt_iff_other o' f x).symm

/-- The condition `Canon.PreservesOrientationAt` for two orientations in the sense of positive
frames is the official one for the corresponding official orientations. -/
theorem preservesAt_otherEquiv_symm_iff (o : Canon.ManifoldOrientation I M)
    (o' : Canon.ManifoldOrientation J N) (f : M → N) (x : M) :
    (Manifold.Orientation.otherEquiv.symm o).PreservesAt (Manifold.Orientation.otherEquiv.symm o')
      f x ↔ Canon.PreservesOrientationAt o o' f x :=
  (Manifold.Orientation.otherEquiv.symm o).preservesAt_iff_other
    (Manifold.Orientation.otherEquiv.symm o') f x

end Published2.Links.ManifoldOrientation
