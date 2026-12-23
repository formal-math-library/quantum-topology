/-
Pull-backs of orientations and the oriented real line in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Manifold3.MappingTorusQuotient

/-!
# Pull-backs of orientations and the oriented line

`Manifold.Orientation.toOther` is the bijection from the orientations of a manifold to those that
the proofs use, which keeps every tangent orientation.  Under it the pull-back of an orientation
along a map with bijective differentials is the pull-back of the proofs, and the standard
orientation of the real line is that of the proofs.

## Main results

* `Published3.Links.OrientationPullback.toOther_comap`: pull-backs agree.
* `Published3.Links.OrientationPullback.toOther_realLineOrientation`: the oriented lines agree.
-/

open scoped Manifold
open Module

namespace Published3.Links.OrientationPullback

universe u v u' v'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The pull-back `Manifold.Orientation.comap` of an orientation along a map with bijective
differentials is the pull-back `Canon.ManifoldOrientation.comap` of the same orientation. -/
theorem toOther_comap (o : Manifold.Orientation I' M') (f : M → M') (hf : ContMDiff I I' 1 f)
    (hf' : ∀ x, Function.Bijective (mfderiv I I' f x)) :
    (o.comap f hf hf').toOther = o.toOther.comap f hf hf' :=
  Manifold.Orientation.toOther_eq_of_preserves
    (Manifold.Orientation.preserves_comap o f hf hf')
    (o.toOther.isOrientationPreserving_comap f hf hf')

/-- The standard orientation `Manifold3.realLineOrientation` of the real line is
`Canon.ManifoldOrientation.real`. -/
theorem toOther_realLineOrientation :
    Manifold3.realLineOrientation.toOther = Canon.ManifoldOrientation.real :=
  rfl

end Published3.Links.OrientationPullback
