import Canon.Lemmas.Links3.Proofs.Sutured.CrossSum
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.DoubleSum

/-!
# The double sum of two sheets of a sutured piece is their double curve sum

The double sum `Canon.Sutured.Piece.doubleSum` of two sheets is cut out by a lift of the quotient of
their maps to the circle.  For narrow windows it is the same set as `Canon.Sutured.Piece.crossSum`,
which needs no lift, so it is the double curve sum of the first sheet and of the second one with the
opposite orientation.

## Main results

* `Published2.Links.DoubleCurveSum.doubleSum_eq_crossSum`: the two sums are the same set.
* `Published2.Links.DoubleCurveSum.exists_isDoubleCurveSum_doubleSum`: it is the double curve sum.
-/

open Set
open Canon.Sutured
open Published3.Links.CrossSum (sheetMap exists_isDoubleCurveSum_crossSum)
open scoped Manifold ContDiff

namespace Published2.Links.DoubleCurveSum

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {v : N → ℝ} {V : Set N} {w : ℝ}

/-- For narrow windows the double sum consists of the points where the rises of the two turns differ
by a half. -/
theorem doubleSum_eq_crossSum (hd : P.IsLiftedPair φ ψ v V) (hw : 0 < w) (hw4 : w ≤ 1 / 4) :
    P.doubleSum w v φ ψ = P.crossSum w φ ψ :=
  ext fun _ => ⟨fun h => ⟨h.1, (hd.mem_doubleSum_iff hw hw4 h.1).1 h⟩,
    fun h => (hd.mem_doubleSum_iff hw hw4 h.1).2 h.2⟩

/-- **The double sum of two transverse sheets is their double curve sum.** The sheets have bicollars
along which the argument of the first map grows and that of the second one falls, and for these and
for narrow windows the double sum is the double curve sum. -/
theorem exists_isDoubleCurveSum_doubleSum [IsManifold (𝓡 3) ∞ N] [T2Space N]
    (hp : P.IsTransversePair φ ψ) (hd : P.IsLiftedPair φ ψ v V) :
    ∃ (S : (sheetMap P φ).Bicollar) (T : (sheetMap P ψ).Bicollar),
      (∀ x t, SignType.sign (φ (S.toFun (x, t))).arg = SignType.sign t) ∧
      (∀ x t, SignType.sign (ψ (T.toFun (x, t))).arg = -SignType.sign t) ∧
      ∃ r > 0, ∀ w ∈ Ioo 0 r,
        Published3.IsDoubleCurveSum S T {x | (x : N) ∈ P.doubleSum w v φ ψ} := by
  obtain ⟨S, T, hS, hT, r, hr, h⟩ := exists_isDoubleCurveSum_crossSum hp
  refine ⟨S, T, hS, hT, min r (1 / 4), lt_min hr (by norm_num), fun w hw => ?_⟩
  rw [doubleSum_eq_crossSum hd hw.1 (hw.2.le.trans (min_le_right _ _))]
  exact h w ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩

end Published2.Links.DoubleCurveSum
