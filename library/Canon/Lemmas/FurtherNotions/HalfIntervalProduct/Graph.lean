import Canon.Lemmas.Checks.HigherBord.BoundaryArrow
import Canon.Lemmas.CobordismSingularities.HalfIntervalEndValue

/-!
# The graph of the standard half-interval

## Main results

* `FurtherNotions.HalfInterval.mem_halfInterval_iff`: the triples of the standard half-interval.
-/

open Bundle HigherBord CobordismProgram

namespace FurtherNotions.HalfInterval

/-- The triples of the standard half-interval: the points of the cube with `1/2 ≤ t_0` at the height
`t_0 - 1/2`, with their tangent vectors, whose component in the direction `0` comes last in the
frame. -/
theorem mem_halfInterval_iff {n : ℕ} (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) :
    z ∈ (halfInterval n).1.1.2 0 ↔ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧
      1 / 2 ≤ z.1.1.2.1 0 ∧ z.1.1.1 = Pi.single 0 (z.1.1.2.1 0 - 1 / 2) ∧
        z.1.2.1 = Pi.single 0 (z.1.2.2 0) ∧
          z.2 = ⟨PUnit.unit, WithLp.toLp 2
            (Fin.snoc (Fin.tail z.1.2.2) (z.1.2.2 0) : Fin (n + 1) → ℝ)⟩ := by
  have hf : ∑ i, z.1.2.2 i • halfIntervalFrame n i =
      WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (Fin.tail z.1.2.2) (z.1.2.2 0)) := by
    obtain ⟨h1, h2⟩ := CobordismSingularities.halfIntervalFrame_apply n z.1.2.2
    rw [← OrthonormalBasis.sum_repr_symm] at *
    ext j
    cases j using Fin.lastCases with
    | last => simpa using h1
    | cast j => simpa [Fin.tail] using h2 j
  refine (Checks.BoundaryArrow.mem_colouredPoint (X := PUnit)
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) PUnit.unit (halfIntervalFrame n)
      z).trans ?_
  rw [hf]
  tauto

end FurtherNotions.HalfInterval
