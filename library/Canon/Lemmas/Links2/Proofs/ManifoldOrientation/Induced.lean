/-
Orientations of vector spaces, of half-spaces and of open subsets: the notions of the proofs and
the official ones.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Published2.ManifoldOrientation.Induced

/-!
# Orientations of vector spaces, half-spaces and open subsets

`Manifold.Orientation.otherEquiv` is the bijection, keeping the orientation of every tangent space,
between the official orientations of a manifold and the orientations `Canon.ManifoldOrientation`
of the proofs.  Under it three constructions of the proofs are the official ones.

## Main results

* `Published2.Links.ManifoldOrientation.otherEquiv_ofModel`: the constant orientation of a vector
  space.
* `Published2.Links.ManifoldOrientation.otherEquiv_halfSpace`: the standard orientation of the
  closed half-space.
* `Published2.Links.ManifoldOrientation.otherEquiv_restrict`: the orientation of an open subset.
* `Published2.Links.ManifoldOrientation.otherEquiv_comap`: pull-back of orientations.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.ManifoldOrientation

/-- The official constant orientation `Manifold.Orientation.ofModel` of an oriented vector space
with its trivial model becomes `Canon.ManifoldOrientation.ofVectorSpace`, for every vector space of
finite dimension. -/
theorem otherEquiv_ofModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    Manifold.Orientation.otherEquiv (Manifold.Orientation.ofModel 𝓘(ℝ, E) o) =
      Canon.ManifoldOrientation.ofVectorSpace o := rfl

/-- The official orientation of the closed half-space becomes
`Canon.ManifoldOrientation.halfSpace`, in every dimension. -/
theorem otherEquiv_halfSpace (n : ℕ) [NeZero n] :
    Manifold.Orientation.otherEquiv (Published2.ManifoldOrientation.halfSpace n) =
      Canon.ManifoldOrientation.halfSpace n :=
  Canon.ManifoldOrientation.ext (funext fun _ => congrArg (fun o => o.orient 0)
    (Manifold.Orientation.toOther_euclidean n))

universe u v u' v'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The official pull-back of an orientation along a map of class `C¹` with bijective differentials
becomes `Canon.ManifoldOrientation.comap`. -/
theorem otherEquiv_comap (o : Manifold.Orientation I' M') (f : M → M') (hf : ContMDiff I I' 1 f)
    (hbij : ∀ x, Function.Bijective (mfderiv I I' f x)) :
    Manifold.Orientation.otherEquiv (o.comap f hf hbij) =
      (Manifold.Orientation.otherEquiv o).comap f hf hbij := by
  refine (Equiv.eq_symm_apply _).1 (Manifold.Orientation.eq_comap_of_preserves hf hbij ?_).symm
  exact (Manifold.Orientation.preserves_toOther_iff _ o f).1
    ((Manifold.Orientation.otherEquiv o).isOrientationPreserving_comap f hf hbij)

/-- The official orientation that an open subset inherits from an oriented manifold becomes
`Canon.ManifoldOrientation.restrict`, for all manifolds with corners. -/
theorem otherEquiv_restrict (o : Manifold.Orientation I M) (U : TopologicalSpace.Opens M) :
    Manifold.Orientation.otherEquiv (Published2.ManifoldOrientation.restrict o U) =
      (Manifold.Orientation.otherEquiv o).restrict U :=
  otherEquiv_comap o _ _ _

end Published2.Links.ManifoldOrientation
