import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Other.Proofs.Knot.Unknot

/-!
# The round unknot

The round circle by which the proofs on knot types stand for the unknot, `Canon.Knot.unknot`, is run
once in the time one.  Up to the parameter `t ↦ 2πt` it is the official unknot `Knot.unknot`, and
the knots of its type are those isotopic to the official trivial link with one component.

## Main results

* `Published2.Links.Unknot.toPeriodOneKnot_unknot`: the two circles agree.
* `Published2.Links.Unknot.type_eq_unknot_iff`: so do the knots isotopic to them.
-/

open scoped Manifold

namespace Published2.Links.Unknot

/-- The official unknot, run once in the time one, is the round unknot of the proofs. -/
theorem toPeriodOneKnot_unknot : Knot.unknot.toPeriodOneKnot = Canon.Knot.unknot :=
  Subtype.ext (Knot.unlink_one_eq_unknot ▸ Knot.Link.toPeriodOne_unlink 1)

/-- A knot of `ℝ³`, run once in the time one, has the type of the round unknot of the proofs exactly
when it is isotopic to the official trivial link with one component. -/
theorem type_eq_unknot_iff {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toPeriodOneKnot.type = Canon.Knot.unknot.type ↔ K.IsotopicB (Knot.trivialLink 1) := by
  rw [← toPeriodOneKnot_unknot, Knot.Link.type_toPeriodOneKnot_eq_iff]
  exact ⟨fun h => h.trans Knot.trivialLink_one_isotopic_unknot.symm,
    fun h => h.trans Knot.trivialLink_one_isotopic_unknot⟩

end Published2.Links.Unknot
