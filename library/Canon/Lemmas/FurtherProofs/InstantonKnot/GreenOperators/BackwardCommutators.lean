/-
Commutators with operators over a line which is read backwards.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BackwardPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commutators

/-!
# Commutators and the direction of the time

Operators of the values do not see the direction of the time. So they commute with operators over a
line which is read backwards, up to the same term.

## Main results

* `FurtherProofs.InstantonKnot.HasCommutator.backward`: the other direction of the time.
* `FurtherProofs.InstantonKnot.HasCommutator.neg_left`: the operators with the other sign.
-/

open MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℝ H₂] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {X X' : H₁ →L[ℝ] H₂}

/-- Operators of the values and paths which are read backwards. -/
theorem backwardPath_compLpL (X : H₁ →L[ℝ] H₂) (f : SquarePaths H₁) :
    backwardPath (X.compLpL 2 volume f) = X.compLpL 2 volume (backwardPath f) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (X.coeFn_compLpL (p := 2) f)
  refine Lp.ext ?_
  filter_upwards [coeFn_backwardPath (X.compLpL 2 volume f), h, coeFn_backwardPath f,
    X.coeFn_compLpL (p := 2) (backwardPath f)] with t h1 h2 h3 h4
  rw [h1, h2, h4, h3]

/-- **The other direction of the time.** -/
theorem HasCommutator.backward (h : HasCommutator R₁ R₂ X X') :
    HasCommutator (backwardOperator R₁) (backwardOperator R₂) X X' := fun f => by
  have h1 := congrArg backwardPath (h (backwardPath f))
  rw [map_sub, backwardPath_compLpL] at h1
  change X.compLpL 2 volume (backwardPath (R₁ (backwardPath f))) -
    backwardPath (R₂ (backwardPath (X.compLpL 2 volume f))) =
      backwardPath (R₂ (backwardPath (X'.compLpL 2 volume (backwardPath (R₁ (backwardPath f))))))
  rw [backwardPath_compLpL, backwardPath_compLpL, backwardPath_backwardPath]
  exact h1

/-- The operators with the other sign. -/
theorem HasCommutator.neg_left (h : HasCommutator R₁ R₂ X X') :
    HasCommutator (-R₁) (-R₂) X (-X') := fun f => by
  have h1 := congrArg Neg.neg (h f)
  simp only [neg_apply, neg_compLpL, map_neg, neg_neg] at h1 ⊢
  rw [← h1]
  abel

end FurtherProofs.InstantonKnot
