/-
The contribution of an invariant disc with boundary on the brane of a torus knot.
-/
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.DiscDeformations
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.DiscWeights

/-!
# The contribution of a disc

The weights of the circle on the deformations and the obstructions of a disc give its contribution
as a quotient of factorials.

## Main results

* `FurtherNotions.TorusKnotBrane.movingEuler_disc`: the quotient of the Euler classes.
-/

namespace FurtherNotions.TorusKnotBrane

open GromovWitten.TorusKnotBrane

/-- The quotient of the Euler classes of the obstructions and the deformations of a disc; the weight
`1` is `w`. -/
theorem movingEuler_disc {K : Type*} [Field K] [CharZero K] {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (hμ : 0 < μ) (ε : ℝ) (w : K) :
    movingEuler (discH1 P Q ε μ).ρ w / movingEuler (discH0 P Q ε μ).ρ w =
      ((P + Q) * μ - 1).factorial / ((P * μ).factorial * (Q * μ).factorial) / w := by
  rw [add_mul]
  exact movingEuler_div_movingEuler _ _ (Nat.mul_pos hP hμ) (Nat.mul_pos hQ hμ) w
    (fun _ hk => finrank_weightPart_discH0 hP hQ hμ ε hk) fun k _ =>
      add_mul P Q μ ▸ finrank_weightPart_discH1 hP hQ hμ ε k

end FurtherNotions.TorusKnotBrane
