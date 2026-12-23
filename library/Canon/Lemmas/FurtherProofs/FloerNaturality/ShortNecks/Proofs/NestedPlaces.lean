/-
Discs between two concentric discs.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckScale
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShortNeck

/-!
# Nested discs

Between a disc and a smaller one with the same centre there are discs of all sizes.

## Main results

* `FurtherProofs.FloerNaturality.NeckPlace.exists_between`: discs between two discs.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {L N : NeckPlace E}

/-- **Discs between two discs**: when the coordinate of `L`, divided by `r * l`, is that of `N`,
there is a disc in the place of `L` divided by `r`. -/
theorem NeckPlace.exists_between {r l : ℝ} (h : IsShrunkCoordinate N.coord L.coord (r * l))
    (hr : r ∈ Ioc (0 : ℝ) 1) (hl : l ∈ Ioc (0 : ℝ) 1) :
    ∃ M : NeckPlace E, IsShrunkCoordinate M.coord L.coord r ∧
      IsShrunkCoordinate N.coord M.coord l := by
  obtain ⟨c, hc, -⟩ := exists_isShrunkCoordinate L.coord L.target hr.1 hr.2
  have hn : ∀ x ∈ (c.coord 0).source, ‖L.coord.coord 0 x‖ = r * ‖c.coord 0 x‖ := fun x hx => by
    rw [hc.coord_eq x hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have key : ∀ x, x ∈ (N.coord.coord 0).source ↔ x ∈ (c.coord 0).source ∧ ‖c.coord 0 x‖ < 4 * l := by
    intro x
    rw [h.mem_source, hc.mem_source]
    refine ⟨fun ⟨hx, h'⟩ => ?_, fun ⟨hx, h'⟩ => ⟨hx.1, ?_⟩⟩
    · have hx' : x ∈ (L.coord.coord 0).source ∧ ‖L.coord.coord 0 x‖ < 4 * r :=
        ⟨hx, by nlinarith [mul_le_of_le_one_right hr.1.le hl.2]⟩
      rw [hn x ((hc.mem_source x).2 hx')] at h'
      exact ⟨hx', lt_of_mul_lt_mul_left (by linarith) hr.1.le⟩
    · rw [hn x ((hc.mem_source x).2 hx)]
      nlinarith [mul_lt_mul_of_pos_left h' hr.1]
  refine ⟨⟨c, hc.target, disjoint_source_of_shrunk hc L.disjoint⟩, hc, hl.1, hl.2, h.target,
    hc.target, key, fun x hx => ?_⟩
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.1.ne'
  have e := (hc.coord_eq x ((key x).1 hx).1).symm.trans (h.coord_eq x hx)
  rw [Complex.ofReal_mul, mul_assoc] at e
  exact mul_left_cancel₀ hr' e

end FurtherProofs.FloerNaturality
