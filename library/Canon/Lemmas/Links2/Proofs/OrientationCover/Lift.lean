import Canon.Lemmas.Links2.Proofs.OrientationCover.Diffeomorphism
import Canon.Other.Proofs.Lemmas.Manifold.OrientationCover.Lift
import Canon.Published2.OrientationCover.Map

/-!
# Lifts to orientation coverings

For a map of class `C¹` with bijective differentials the proofs have a lift to the orientation
covering of the target, when the source is oriented, and a map of the orientation coverings.  The
diffeomorphism that keeps the pairs of a point and an orientation carries the official maps to them.

## Main results

* `Published2.Links.OrientationCover.diffeomorph_lift`: the lifts agree.
* `Published2.Links.OrientationCover.diffeomorph_map`: the maps of orientation coverings agree.
-/

open Function
open scoped Manifold

namespace Published2.Links.OrientationCover

universe u v v' w w'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {F H' : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type w'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- **The lifts agree.**  For every orientation of the source the lift of the proofs is the official
one. -/
theorem diffeomorph_lift {f : N → M} (hf : ContMDiff J I 1 f)
    (hf' : ∀ y, Bijective (mfderiv J I f y)) (o : Manifold.Orientation J N) (y : N) :
    diffeomorph I M 1 (Published2.OrientationCover.orientedLift f hf hf' o y) =
      Canon.OrientationCover.lift o.toOther f hf' y :=
  rfl

/-- **The maps of orientation coverings agree.**  The diffeomorphisms carry the official map to the
one of the proofs. -/
theorem diffeomorph_map {g : M → M'} (hg : ContMDiff I I 1 g)
    (hg' : ∀ y, Bijective (mfderiv I I g y)) (ξ : Published2.OrientationCover I M) :
    diffeomorph I M' 1 (Published2.OrientationCover.map g hg hg' ξ) =
      Canon.OrientationCover.map g (hg.mdifferentiable one_ne_zero) hg' (diffeomorph I M 1 ξ) := by
  refine Canon.OrientationCover.eq_lift_of_preservesOrientation rfl ?_
  rw [Canon.differential_comp (hg.mdifferentiable one_ne_zero _)
    ((Canon.OrientationCover.isLocalDiffeomorph_base (n := 1)
      (diffeomorph I M 1 ξ)).contMDiffAt.mdifferentiableAt one_ne_zero)]
  exact (Canon.OrientationCover.preservesOrientation_base (diffeomorph I M 1 ξ)).comp
    (Canon.preservesOrientation_push (LinearEquiv.ofBijective _ (hg' ξ.proj)) ξ.localOrientation)

end Published2.Links.OrientationCover
