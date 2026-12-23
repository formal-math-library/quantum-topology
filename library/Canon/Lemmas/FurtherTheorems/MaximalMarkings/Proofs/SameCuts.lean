/-
Maximal markings with the same cuts are joined.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.AnnulusStars
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.PointSlide

/-!
# Maximal markings with the same cuts

The points of the cuts may be slid along them, and the stars of each piece may be exchanged.  So
maximal markings with the same cuts are joined by elementary moves.

## Main results

* `FurtherTheorems.MaximalMarkings.isJoined_of_curves_points`: the same cuts and points.
* `FurtherTheorems.MaximalMarkings.isJoined_of_curves`: the same cuts.
-/

open scoped Manifold ContDiff
open Surface hiding Marking MarkingClass
open FurtherTheory

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {M N : Marking X}

/-- **The same cuts and points.**  Maximal markings with the same cuts and points are joined. -/
theorem isJoined_of_curves_points (hM : IsMaximal M) (hN : IsMaximal N)
    (hc : M.curves = N.curves) (hp : M.points = N.points) : IsJoined M N :=
  isJoined_of_starsJoined hM hN hc hp fun U hU =>
    (hM U hU).starsJoined (isCutSystem M) (hc ▸ hp ▸ hN U (hc ▸ hU))

/-- **The same cuts.**  Maximal markings with the same cuts are joined. -/
theorem isJoined_of_curves (hM : IsMaximal M) (hN : IsMaximal N) (h : M.curves = N.curves) :
    IsJoined M N := by
  obtain ⟨L, hL, hc, hp, hj⟩ := exists_points hM (h ▸ isCutSystem N)
  exact isMoveRelation_isJoined.trans hj (isJoined_of_curves_points hL hN (hc.trans h) hp)

end FurtherTheorems.MaximalMarkings
