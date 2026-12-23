/-
The point sum of a domain on a toroidal grid is four times its point measure.
-/
import Canon.Lemmas.FloerAnalysis.Grid.DomainGrading
import Canon.Published2.Grid.Domain

/-!
# Point measures of domains on a grid

At a crossing of the circles of a toroidal grid the official local multiplicity of a domain is the
mean of its coefficients in the four squares around the crossing, while the proofs'
`FloerAnalysis.Grid.cellSum` is their sum.  The point measure and the point sum at a grid state add
these up over the points of the state.

## Main results

* `Published2.Links.GridPointMeasure.cellSum_eq`: the cell sum is four times the local multiplicity.
* `Published2.Links.GridPointMeasure.pointSum_eq`: the point sum is four times the point measure.
-/

namespace Published2.Links.GridPointMeasure

variable {n : ℕ} [NeZero n]

/-- The sum of the coefficients of a domain in the four squares around a crossing is four times its
official local multiplicity there, for every domain and every crossing. -/
theorem cellSum_eq (D : Fin n × Fin n → ℤ) (i j : Fin n) :
    (FloerAnalysis.Grid.cellSum D i j : ℚ) = 4 * GridDomain.localMultiplicity D i j := by
  simp only [FloerAnalysis.Grid.cellSum, FloerAnalysis.Grid.prevCircle, finRotate_symm_apply,
    GridDomain.localMultiplicity]
  push_cast
  ring

/-- The proofs' point sum of a domain at a grid state is four times the official point measure, for
every domain and every state of a grid with at least one square. -/
theorem pointSum_eq (D : Fin n × Fin n → ℤ) (x : Grid.State n) :
    (FloerAnalysis.Grid.pointSum D x : ℚ) = 4 * GridDomain.pointMeasure D x := by
  rw [FloerAnalysis.Grid.pointSum, GridDomain.pointMeasure, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => cellSum_eq D i (x i)

end Published2.Links.GridPointMeasure
