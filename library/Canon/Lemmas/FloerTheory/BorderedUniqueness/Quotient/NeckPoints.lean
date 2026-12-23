/-
Lemmas only: the neck marks as points of the sectors in the neck.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.Sectors
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Based

/-!
# Neck marks and sectors

The neck marks other than the basepoint are at the radius `1/4` between two following angles of
the neck, so they are among finitely many points of the sectors there.

## Main results

* `FloerTheory.BorderedUniqueness.exists_neckPoints`: the points.
-/

open scoped Real
open Set BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedPairing
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1}

/-- The neck marks other than the basepoint are in sectors at the radius `1/4`. -/
theorem exists_neckPoints (L : AnalyticBorderedDiagram W.reverse)
    (H : AnalyticBorderedDiagram W) :
    ∃ M : Set (ℝ × ℝ), M.Finite ∧
      (∀ m ∈ M, m.1 ∈ Ioo (1 / 16 : ℝ) 1 ∧ ∃ j, InSector (neckAngle L H · m.1) j m.2) ∧
      ∀ z ∈ neckMarks L H, z = gluedBasepoint L H ∨ ∃ m ∈ M, neckAt L H m.1 m.2 = z := by
  refine ⟨range fun q : Fin 3 => (1 / 4, (neckAngle L H q.castSucc (1 / 4) +
    neckAngle L H q.succ (1 / 4)) / 2), finite_range _, ?_, fun z hz => hz.imp id
    fun ⟨q, hq⟩ => ⟨_, ⟨q, rfl⟩, hq⟩⟩
  rintro _ ⟨q, rfl⟩
  have hanti := neckAngle_strictAnti L H (1 / 4)
  have hlt := hanti q.castSucc_lt_succ
  simp only at hlt
  have h1 := neckAngle_mem L H q.succ (1 / 4)
  have h2 := neckAngle_mem L H q.castSucc (1 / 4)
  refine ⟨⟨by norm_num, by norm_num⟩, exists_inSector hanti
    ⟨by linarith [h1.1], by linarith [h2.2]⟩ fun q' hq' => ?_⟩
  rcases le_or_gt (q' : ℕ) q with hle | hgt
  · linarith [hanti.antitone (show q' ≤ q.castSucc from hle)]
  · linarith [hanti.antitone (show q.succ ≤ q' from hgt)]

end FloerTheory.BorderedUniqueness

end
