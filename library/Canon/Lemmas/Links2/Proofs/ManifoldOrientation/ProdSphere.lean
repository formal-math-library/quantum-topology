/-
Orientations of products and of spheres: the notions of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Manifold.SphereOrientation

/-!
# Orientations of products and spheres

`Canon.ManifoldOrientation` and `Manifold.Orientation` are two structures for the orientations of a
smooth manifold.  `Manifold.Orientation.otherEquiv` is a bijection between them that keeps the
orientation of every tangent space.  Under it the product orientation
`Canon.ManifoldOrientation.prod` and the orientation `Canon.ManifoldOrientation.sphere` of the unit
sphere are the official ones.

## Main results

* `Published2.Links.ManifoldOrientation.otherEquiv_prod`,
  `Published2.Links.ManifoldOrientation.prod_orient`: product orientations.
* `Published2.Links.ManifoldOrientation.otherEquiv_sphereOrientation`,
  `Published2.Links.ManifoldOrientation.sphere_orient`: orientations of spheres.
-/

open scoped Manifold

namespace Published2.Links.ManifoldOrientation

section Prod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- The official product `Manifold.Orientation.prod` of two orientations of manifolds becomes the
product `Canon.ManifoldOrientation.prod` under the bijection of the two structures of
orientations, for all manifolds with corners. -/
theorem otherEquiv_prod (o : Manifold.Orientation I M) (o' : Manifold.Orientation J N) :
    Manifold.Orientation.otherEquiv (o.prod o') =
      (Manifold.Orientation.otherEquiv o).prod (Manifold.Orientation.otherEquiv o') :=
  o.toOther_prod o'

/-- At every point of `M × N` the product `Canon.ManifoldOrientation.prod o o'` is the official
product orientation. -/
theorem prod_orient (o : Canon.ManifoldOrientation I M) (o' : Canon.ManifoldOrientation J N)
    (p : M × N) :
    (o.prod o').orient p = ((Manifold.Orientation.otherEquiv.symm o).prod
      (Manifold.Orientation.otherEquiv.symm o')).toFun p :=
  congrArg (fun q => q.orient p) (Manifold.Orientation.toOther_prod
    (Manifold.Orientation.otherEquiv.symm o) (Manifold.Orientation.otherEquiv.symm o')).symm

end Prod

/-- The official orientation `Manifold.sphereOrientation n` of the unit sphere becomes
`Canon.ManifoldOrientation.sphere n` under the bijection of the two structures of orientations, in
every dimension. -/
theorem otherEquiv_sphereOrientation (n : ℕ) :
    Manifold.Orientation.otherEquiv (Manifold.sphereOrientation n) =
      Canon.ManifoldOrientation.sphere n :=
  Manifold.toOther_sphereOrientation n

/-- At every point of the unit sphere `Canon.ManifoldOrientation.sphere` is the official
orientation. -/
theorem sphere_orient (n : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (Canon.ManifoldOrientation.sphere n).orient x = (Manifold.sphereOrientation n).toFun x :=
  congrArg (fun q => q.orient x) (otherEquiv_sphereOrientation n).symm

end Published2.Links.ManifoldOrientation
