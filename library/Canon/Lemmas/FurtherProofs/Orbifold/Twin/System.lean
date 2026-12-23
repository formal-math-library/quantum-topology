/-
Perturbations by twin traces of the connections on several bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothTermSum
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Data
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Part

/-!
# Perturbations on all bundles

A linear combination of cylinder functions of twin traces is a function of the connections on each
bundle over an orbifold which has a trivialisation over a given part, and for which the closed
curves in a given region have signs.  So one perturbation changes the Chern-Simons functions of all
these bundles.

## Main definitions

* `FurtherProofs.Orbifold.TwinBundle`: bundles with a trivialisation and signs of closed curves.
* `FurtherProofs.Orbifold.TwinBundle.eval`: the function of a perturbation.
* `FurtherProofs.Orbifold.TwinBundle.IsTerm`: the slice terms with this function.
-/

open scoped Manifold Quaternion
open TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {R : Set X}

variable (T e R) in
/-- A bundle with a trivialisation over the part where the orbifold has the frame `e`, and signs of
the closed curves in the region `R`. -/
structure TwinBundle where
  /-- The bundle. -/
  bundle : QuaternionBundle T
  /-- The trivialisation. -/
  trivialization : bundle.Trivialization e
  /-- The signs. -/
  sign : (ℝ → U) → ℝ
  isSign : IsSign {y : U | y.1.1 ∈ R} sign

namespace TwinBundle

variable (Y : TwinBundle T e R) (π : List (ℝ × TwinData {y : U | y.1.1 ∈ R}))

/-- The function of a perturbation. -/
def eval (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : ℝ :=
  (π.map fun t => t.1 * t.2.eval e Y.sign (Y.trivialization.connection a)).sum

/-- The slice term `S` is smooth and has the function of the perturbation. -/
structure IsTerm [MeasurableSpace X] [BorelSpace X] (S : SliceTerm Y.bundle) : Prop where
  isSmoothTerm : S.IsSmoothTerm
  function_eq {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : Y.bundle.IsConnection a →
    S.function a = Y.eval π a

end TwinBundle

end FurtherProofs.Orbifold
