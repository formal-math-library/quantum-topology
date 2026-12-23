import Canon.Lemmas.Parabolic.Torus.Quasilinear.Energy
import Canon.Published3.Analysis.SecondOrderOperator
import Canon.Published3.Analysis.SobolevInner

/-!
# Sobolev norms and second-order operators on the torus

The existence theory of parabolic systems on the torus uses a squared Sobolev norm over the unit
cube and the principal part of a quasilinear system. They are values of the official Sobolev inner
product and of the official operator of second order.

## Main results

* `Published3.Links.TorusSobolev.sob_eq`: the Sobolev norms.
* `Published3.Links.TorusSobolev.principal_eq`: the principal part.
-/

open MeasureTheory

namespace Published3.Links.TorusSobolev

variable {d : ℕ}

/-- **Sobolev norms over the unit cube agree**: the squared norm is the Sobolev inner product of the
function with itself, for the coordinate directions. -/
theorem sob_eq (k : ℕ) (f : (Fin d → ℝ) → ℝ) :
    Parabolic.sob k f =
      sobolevInner (volume.restrict (Parabolic.cube d)) (fun i => Pi.single i 1) k f f := by
  induction k generalizing f with
  | zero => simp [Parabolic.sob, sobolevInner, pow_two]
  | succ k ih =>
    exact congrArg₂ (· + ·) (by simp [pow_two]) (Finset.sum_congr rfl fun i _ => ih _)

/-- **The principal part of a quasilinear system** at the time `t` and the tuple `U` is the official
operator of second order along the fields of the system, without terms of lower order. -/
theorem principal_eq {m L : ℕ} (S : Parabolic.QuasilinearSystem d m L) (t : ℝ)
    (U : Fin m → (Fin d → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ) :
    S.principal t U w =
      secondOrderOperator S.X (fun x => Matrix.of fun a b => S.coeff t U a b x) 0 0 w := by
  funext x
  simp only [secondOrderOperator, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  rfl

end Published3.Links.TorusSobolev
