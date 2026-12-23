/-
Operators of the values of paths which take longer.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.DilatedPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartTurns

/-!
# Turns of the values of paths which take longer

If the unit of time is changed, operators of the values commute with the new Green operators up to
the same terms.  So turns of the values stay turns.

## Main results

* `FurtherProofs.InstantonKnot.HasCommutator.dilated`: **commutators** for another unit of time.
* `FurtherProofs.InstantonKnot.IsTurn.dilated`: **turns** for another unit of time.
-/

open MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R : PathOperator H} {R' : PathOperator H'} {X X' : H →L[ℝ] H'} {c : ℝ}

/-- Operators of the values do not change the unit of time. -/
theorem compLpL_dilatedPath (hc : 0 < c) (X : H →L[ℝ] H') (f : SquarePaths H) :
    X.compLpL 2 volume (dilatedPath hc f) = dilatedPath hc (X.compLpL 2 volume f) := by
  have h1 : ∀ᵐ t, (X.compLpL 2 volume f) (t / c) = X (f (t / c)) := by
    have h1 := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc.ne')).ae
      (X.coeFn_compLpL (p := 2) f)
    filter_upwards [h1] with t ht
    rwa [div_eq_inv_mul]
  refine Lp.ext ?_
  filter_upwards [X.coeFn_compLpL (p := 2) (dilatedPath hc f), coeFn_dilatedPath hc f,
    coeFn_dilatedPath hc (X.compLpL 2 volume f), h1] with t h2 h3 h4 h5
  rw [h2, h3, h4, h5, map_smul]

/-- Operators of the values commute with operators on paths which take longer, up to the same
terms. -/
theorem HasCommutator.dilated (h : HasCommutator R R' X X') (hc : 0 < c) :
    HasCommutator (dilatedOperator hc R) (dilatedOperator hc R') X X' := fun f => by
  have h1 := congrArg (dilatedPath hc) (h ((dilatedPath hc).symm f))
  have h2 : (dilatedPath hc).symm (X.compLpL 2 volume f) =
      X.compLpL 2 volume ((dilatedPath hc).symm f) := by
    rw [(dilatedPath hc).symm_apply_eq, ← compLpL_dilatedPath, (dilatedPath hc).apply_symm_apply]
  change X.compLpL 2 volume (dilatedPath hc (R ((dilatedPath hc).symm f))) -
    dilatedPath hc (R' ((dilatedPath hc).symm (X.compLpL 2 volume f))) =
      dilatedPath hc (R' ((dilatedPath hc).symm (X'.compLpL 2 volume
        (dilatedPath hc (R ((dilatedPath hc).symm f))))))
  rw [h2, compLpL_dilatedPath, compLpL_dilatedPath, (dilatedPath hc).symm_apply_apply, ← map_sub,
    h1]

/-- Turns of the values of paths which take longer. -/
theorem IsTurn.dilated {g d : H →L[ℝ] H} (h : IsTurn R (.const ℝ g) (.const ℝ d)) (hc : 0 < c) :
    IsTurn (dilatedOperator hc R) (.const ℝ g) (.const ℝ d) := by
  obtain ⟨h0, g', d', h1, h2, h3, h4⟩ := isTurn_const_iff.1 h
  exact isTurn_const_iff.2 ⟨h0.dilated hc, g', d', h1, h2, h3, h4.dilated hc⟩

end FurtherProofs.InstantonKnot
