import Canon.Lemmas.Manifold.OrientationCover.OrientableOpen
import Canon.Published2.OrientationCover

/-!
# The section of the orientation covering given by an orientation

An orientation of an open subset `U` of a manifold is a section of the orientation covering over
`U`.  The proofs use a function on the whole manifold, with arbitrary local orientations outside of
`U`.

* `Published2.Links.OrientationCover.sectionOfOpens_eq`: on `U` it is the official section.
-/

open scoped Manifold

namespace Published2.Links.OrientationCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **The sections agree**: for every open subset `U` of a manifold and every orientation of `U`,
the section `Manifold.TwistedIBundle.Cover.sectionOfOpens` of the proofs takes at the points of `U`
the values of the official section. -/
theorem sectionOfOpens_eq {U : TopologicalSpace.Opens M} (o : Manifold.Orientation I U) (x : U) :
    Manifold.TwistedIBundle.Cover.sectionOfOpens U o x =
      Published2.OrientationCover.ofOrientation o x :=
  Manifold.TwistedIBundle.Cover.sectionOfOpens_of_mem U o x.2

end Published2.Links.OrientationCover
