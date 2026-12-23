/-
Integral splittings of all brick webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies

/-!
# Integral splittings of brick webs

Every brick web is swept with a small tilt, so it has the properties that pass through the moves of
brick webs, such as an integral splitting.

* `GlFoam.ColumnWord.BrickMoves.of_isGl`: properties of all brick webs.
* `GlFoam.Brick.hasIntegralSplitting_web`: the splitting.
-/

namespace GlFoam

open Brick PlaneWeb in
/-- A property of webs that depends on their events only and passes through the moves of brick webs
holds of every brick web of thickness at most `N`. -/
theorem ColumnWord.BrickMoves.of_isGl {N : ℕ} {P : PlaneWeb → Prop} (hP : IsTraceInvariant P)
    (hQ : ColumnWord.BrickMoves N fun H => P (web H)) {H : ℤ × ℤ →₀ ℤ} (hgl : (web H).IsGl N) :
    P (web H) := by
  have h : IsSmallTilt H (H.support.sup fun p => p.1.natAbs + 1)
      (1 / (2 * (H.support.sup fun p => p.1.natAbs + 1 : ℕ) + 2)) := by
    refine ⟨by positivity, ?_, fun p hp => ?_⟩
    · rw [one_div_mul_eq_div, div_lt_one (by positivity)]
      linarith
    · have : p.1.natAbs + 1 ≤ _ :=
        Finset.le_sup (f := fun p : ℤ × ℤ => p.1.natAbs + 1) (Finsupp.mem_support_iff.2 hp)
      omega
  obtain ⟨es, hes⟩ := (isSweep_web h).exists_hasSweep
  exact hQ.of_hasSweep hP h.pos hes hgl

namespace Brick

/-- **Every brick web has an integral splitting.** -/
theorem hasIntegralSplitting_web (N : ℕ) (H : ℤ × ℤ →₀ ℤ) : HasIntegralSplitting N (web H) := by
  by_cases hgl : (web H).IsGl N
  · exact (brickMoves_hasIntegralSplitting N).of_isGl (isTraceInvariant_hasIntegralSplitting N) hgl
  · refine HasIntegralSplitting.of_isEmpty fun c hc => hgl fun e => ?_
    rw [← hc.1 e]
    simpa using Finset.card_le_univ (c e)

end Brick

end GlFoam
