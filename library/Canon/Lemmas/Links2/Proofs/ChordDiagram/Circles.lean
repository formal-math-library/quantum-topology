/-
The skeletons of links and of long knots in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.ChordDiagram.Skeleton
import Canon.Topology.Knot.Invariant.Basic

/-!
# The skeletons of links and of long knots

In the proofs the skeleton of a link with `m` components is given by its `m` circles, and the
skeleton of a long knot by its one interval.  They are the official skeletons of a link with `m`
components and of one vertical line: the chord diagrams on them agree.

## Main results

* `Published2.Links.TangleChord.bare_eq_circles_iff`: the official skeleton of a link with `m`
  components is the only one with `m` circles and no interval.
* `Published2.Links.TangleChord.circlesEquiv`, `Published2.Links.TangleChord.circleEquiv` and
  `Published2.Links.TangleChord.intervalEquiv`: the chord diagrams on `m` circles, on one circle and
  on one interval.
-/

namespace Published2.Links.TangleChord

open Canon.FiniteType (Skeleton)
open TangleSkeleton (linesCircles)

/-- **The official skeleton of a link with `m` components is the only official skeleton that has
the circles and intervals of the proofs' skeleton of `m` circles.** -/
theorem bare_eq_circles_iff {T : TangleSkeleton} {m : ℕ} :
    bare T = .circles m ↔ T = TangleSkeleton.ofLink m := by
  constructor
  · obtain ⟨c, a, t, b, e⟩ := T
    intro h
    obtain ⟨rfl, rfl⟩ := Skeleton.mk.inj h
    have hc : 0 = t + b := by simpa using Fintype.card_congr e
    obtain rfl : t = 0 := by omega
    obtain rfl : b = 0 := by omega
    exact congrArg (TangleSkeleton.mk c 0 0 0) (Subsingleton.elim _ _)
  · rintro rfl
    rfl

/-- **The `m` circles of the proofs are the official skeleton of a link with `m` components**: they
have the same chord diagrams. -/
noncomputable def circlesEquiv (m n : ℕ) : Canon.FiniteType.ChordDiagram (.circles m) n ≃
    Quotient (isoSetoid (TangleSkeleton.ofLink m) n) :=
  diagramEquiv (TangleSkeleton.ofLink m) n

/-- **The circle of the proofs is the official skeleton of a knot**, a link with one component: they
have the same chord diagrams. -/
noncomputable def circleEquiv (n : ℕ) : Canon.FiniteType.ChordDiagram .circle n ≃
    Quotient (isoSetoid (TangleSkeleton.ofLink 1) n) :=
  circlesEquiv 1 n

/-- **The interval of the proofs is the official skeleton of one vertical line**, without circles:
they have the same chord diagrams. -/
noncomputable def intervalEquiv (n : ℕ) : Canon.FiniteType.ChordDiagram .interval n ≃
    Quotient (isoSetoid (linesCircles 1 0) n) :=
  linesCirclesEquiv .interval n

end Published2.Links.TangleChord
