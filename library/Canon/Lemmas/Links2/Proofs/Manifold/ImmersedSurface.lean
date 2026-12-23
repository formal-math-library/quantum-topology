/-
Double points and parallel copies of immersed surfaces: the notions agree.
-/
import Canon.Published2.ImmersedSurface

/-!
# Double points and parallel copies of immersed surfaces

The library has, beneath its framed immersed spheres, the pushoff of such a sphere and maps to a
4-manifold that have only transverse double points.  The pushoff is the official parallel copy, and
the condition on the double points is the official one for 4-manifolds.

## Main results

* `Published2.Links.Manifold.pushoff_eq`
* `Published2.Links.Manifold.hasTransverseDoublePointsOn_iff`
-/

open scoped Manifold ContDiff

namespace Published2.Links.Manifold

/-- **Pushoffs.** The pushoff of a framed immersed sphere along a vector of the fibre is its
official parallel copy at this vector. -/
theorem pushoff_eq {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] (g : _root_.Manifold.FramedImmersedSphere M)
    (v : EuclideanSpace ℝ (Fin 2)) : g.pushoff v = ImmersedSurface.pushoff g v :=
  rfl

/-- **Double points.** A map to a 4-manifold with boundary has only transverse double points on a
set exactly when it does so in the official sense, which is stated for maps between manifolds of any
dimensions. -/
theorem hasTransverseDoublePointsOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A]
    [ChartedSpace H A] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    {f : A → M} {s : Set A} : _root_.Manifold.HasTransverseDoublePointsOn I f s ↔
      ImmersedSurface.HasTransverseDoublePointsOn I (𝓡∂ 4) f s :=
  Iff.rfl

end Published2.Links.Manifold
