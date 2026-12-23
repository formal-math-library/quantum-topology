/-
The unit quaternions are round.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RoundGauge
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.RoundFrame

/-!
# The curvature of the unit quaternions

The brackets of the right-invariant fields are constant, and so is the Levi-Civita connection in
their frame. This gives the curvature of the round sphere.

## Main result

* `FurtherProofs.Orbifold.TetrahedralEnd.isRound_roundFrame`: the unit quaternions are round.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold StatementNotions.Berger

noncomputable section

namespace FurtherProofs.Orbifold.TetrahedralEnd

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- **The unit quaternions are round.** -/
theorem isRound_roundFrame : roundFrame.IsRound := by
  let ε (i j m : Fin 3) : ℤ := ((Pi.single i 1 : Fin 3 → ℤ) ⨯₃ Pi.single j 1) m
  have h0 (k : roundFrame.Index) (i : Fin 3) (x : S3) :
      roundFrame.gauge k i x = rightFrame x (EuclideanSpace.single i 1) := by
    change ∑ j, (1 : Matrix (Fin 3) (Fin 3) ℝ) i j • rightFrame x (EuclideanSpace.single j 1) = _
    simp [Matrix.one_apply]
  have h1 (k : roundFrame.Index) (i j m : Fin 3) (x : S3) :
      roundFrame.bracket k i j m x = -2 * ε i j m := by
    have h2 : VectorField.mlieBracket (𝓡 3) (roundFrame.gauge k i) (roundFrame.gauge k j) x =
        ∑ m, (-2 * (ε i j m : ℝ)) • roundFrame.gauge k m x := by
      rw [funext (h0 k i), funext (h0 k j), mlieBracket_rightFrame]
      simp only [h0, ← map_smul, ← map_sum]
      refine congrArg (rightFrame x) (PiLp.ext fun m => ?_)
      fin_cases i <;> fin_cases j <;> fin_cases m <;>
        simp [ε, cross_apply, Fin.sum_univ_three]
    rw [InstantonKnot.MetricFrame.bracket, h2, map_sum]
    simp [(roundFrame.isLocalFrameOn_gauge k).coeff_self (mem_univ x)]
  have h2 (k : roundFrame.Index) (i j m : Fin 3) :
      roundFrame.leviCivita k i j m = fun _ => -(ε i j m : ℝ) := by
    funext x
    have h3 : ε j m i = ε i j m ∧ ε m i j = ε i j m := by
      revert i j m
      decide
    rw [InstantonKnot.MetricFrame.leviCivita, h1, h1, h1, h3.1, h3.2]
    ring
  refine InstantonKnot.MetricFrame.isRound_iff.2 fun k x _ i j m l => ?_
  have h4 : ∑ p, (ε i m p * ε j p l - ε j m p * ε i p l) + 2 * ∑ p, ε i j p * ε p m l =
      (if m = i ∧ l = j then 1 else 0) - if m = j ∧ l = i then 1 else 0 := by
    revert i j m l
    decide
  have h5 := congrArg (Int.cast (R := ℝ)) h4
  push_cast at h5
  rw [InstantonKnot.MetricFrame.riemann]
  simp only [h1, h2, frameDeriv_fun_const]
  rw [← h5]
  simp [Finset.mul_sum, mul_assoc]

end FurtherProofs.Orbifold.TetrahedralEnd
