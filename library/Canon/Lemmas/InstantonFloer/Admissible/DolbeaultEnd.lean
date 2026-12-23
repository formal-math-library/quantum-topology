/-
The operator with the end `∂̄ + ∂̄*` that orients a critical connection.
-/
import Canon.InstantonFloer.Admissible.Orientation.PathOperators
import Canon.Lemmas.InstantonFloer.Webs.CylinderDolbeault

/-!
# The end `∂̄ + ∂̄*`

A critical connection `α` is oriented by an operator over the cylinder that interpolates between its
linearised operator at `+∞` and a complex linear operator at `-∞`.  In the source this is the
operator `∂̄_α + ∂̄_α*` of the almost complex structure `J` of the cylinder with `J (∂/∂t) = ξ`, for
the unit vector field `ξ`.  The operator `InstantonFloer.Admissible.endOperator` has another complex
linear end.  The two are compared through operators with both complex linear ends.

## Main definitions

* `InstantonFloer.Admissible.dolbeaultHomotopy`: the operators between the three.
* `InstantonFloer.Admissible.dolbeaultEndOperator`: the operator with the end `∂̄_α + ∂̄_α*`.
* `InstantonFloer.Admissible.dolbeaultSwitch`: the complex linear operator with the two ends.
-/

open Set InstantonWeb
open InstantonWeb.Dolbeault (cylinderOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {g : BifoldMetric A} {w : Set M} (ξ : UnitField g) (π : Perturbation A univ w)
  {P : BifoldBundle A} (L : SpinLift P (univ \ (S ∪ w))) (α : FrameOneForm A)

/-- The operators `(1 - s) D + s ((1 - χ) C + χ (∂̄_α + ∂̄_α*))` over the cylinder for functions `s`
and `χ` of the time.  Here `D` is the linearised operator of the constant path `α`, `C` its complex
version in `InstantonFloer.Admissible.endOperator`, and `∂̄_α + ∂̄_α*` the operator of the almost
complex structure that carries `∂/∂t` to `ξ` (`InstantonWeb.Dolbeault.cylinderOperator`). -/
def dolbeaultHomotopy (s χ : ℝ → ℝ) (u : FramePairPath A) : FramePairPath A :=
  fun t => (1 - s t) • pathOperator ξ π L (fun _ => α) (fun _ => 0) u t +
    s t • ((1 - χ t) • pathOperator ξ π L (fun _ => α) (fun _ => 1) u t +
      χ t • restrictPair (cylinderOperator g ξ.toFun (fun _ => α) u t))

/-- **The operator of the source that orients** `α`: over the cylinder it interpolates between the
linearised operator of `α`, which it is after the time `0`, and `∂̄_α + ∂̄_α*`, which it is before
the time `-1`.  Its orientations are those of `InstantonFloer.Admissible.endOperator`:
`InstantonFloer.Admissible.existsUnique_equiv_dolbeaultEndOperator`. -/
def dolbeaultEndOperator : FramePairPath A → FramePairPath A :=
  dolbeaultHomotopy ξ π L α (fun t => Real.smoothTransition (-t)) fun _ => 1

/-- The complex linear operator that is `∂̄_α + ∂̄_α*` before the time `-1` and the complex version
of the linearised operator in `InstantonFloer.Admissible.endOperator` after the time `0`. -/
def dolbeaultSwitch : FramePairPath A → FramePairPath A :=
  dolbeaultHomotopy ξ π L α (fun _ => 1) fun t => Real.smoothTransition (-t)

variable {ξ π L α} {u : FramePairPath A} {t : ℝ}

/-- Late the operator is the linearised one. -/
theorem dolbeaultEndOperator_of_nonneg (ht : 0 ≤ t) :
    dolbeaultEndOperator ξ π L α u t = pathOperator ξ π L (fun _ => α) (fun _ => 0) u t := by
  rw [dolbeaultEndOperator, dolbeaultHomotopy, Real.smoothTransition.zero_of_nonpos (by linarith),
    sub_zero, one_smul, zero_smul, add_zero]

/-- Early the operator is `∂̄_α + ∂̄_α*`. -/
theorem dolbeaultEndOperator_of_le_neg_one (ht : t ≤ -1) :
    dolbeaultEndOperator ξ π L α u t =
      restrictPair (cylinderOperator g ξ.toFun (fun _ => α) u t) := by
  rw [dolbeaultEndOperator, dolbeaultHomotopy, Real.smoothTransition.one_of_one_le (by linarith),
    sub_self, zero_smul, zero_smul, zero_add, zero_add, one_smul, one_smul]

end InstantonFloer.Admissible
