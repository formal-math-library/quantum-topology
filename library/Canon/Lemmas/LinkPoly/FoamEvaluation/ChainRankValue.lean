import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecial
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovChainRank
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies

/-!
# The value of the graded rank of the chains

The chains of a diagram have at most one graded rank in each homological degree.  With rational
coefficients it is the sum of the shifted MOY evaluations of the resolutions in this degree.

## Main results

* `GlFoam.DrawnDiagram.HasChainRank.unique`: there is at most one graded rank.
* `GlFoam.DrawnDiagram.hasChainRank_iff_eq_sum`: its value.
-/

set_option maxSynthPendingDepth 3

open LaurentPolynomial

namespace GlFoam.DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {i : ℤ} {p q : LaurentPolynomial ℤ}

/-- **The chains have at most one graded rank.** -/
theorem HasChainRank.unique {k : Type} [CommRing k] [Nontrivial k] (hp : D.HasChainRank N k i p)
    (hq : D.HasChainRank N k i q) : p = q :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun j =>
    (hp.finrank_specialComplex j).2.symm.trans (hq.finrank_specialComplex j).2

/-- **The graded rank of the chains is the sum of the shifted MOY evaluations** of the resolutions
in the homological degree, and no other polynomial. -/
theorem hasChainRank_iff_eq_sum : D.HasChainRank N ℚ i p ↔
    p = ∑ r : {r : D.State // D.stateDegree r = i},
      T (D.stateShift N r) * (D.resolution r).moyEvaluation N := by
  have h := D.hasChainRank_chainRank N (fun r =>
    (D.hasDualFamilies_resolution_of_moves N (isTraceInvariant_hasDualFamilies N)
      (Brick.brickMoves_hasDualFamilies N) r).hasHomogeneousBasis) i
  exact ⟨fun hp => hp.unique h, fun hp => hp ▸ h⟩

end GlFoam.DrawnDiagram
