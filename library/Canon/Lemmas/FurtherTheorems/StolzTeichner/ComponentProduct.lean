/-
Tensor products of field theories of dimension 0|1 on families with several components.
-/
import Canon.FurtherTheorems.StolzTeichner

/-!
# Tensor products on several components

On a family with `k` components the value of a tensor product of theories is the product of the two
values up to a sign, which comes from moving the factors of the components past one another.

## Main results

* `FurtherTheorems.StolzTeichner.coeff_tensorProduct`: the coefficient in a frame.
-/

open Supermanifold
open scoped Manifold ContDiff

universe u

namespace FurtherTheorems.StolzTeichner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {m n : ℤ}
  {S T : Supermanifold.{u}}

/-- **The tensor product on `k` components** is the product of the two values, multiplied by the
sign `(-1) ^ (m n k (k - 1) / 2)`. -/
theorem coeff_tensorProduct (Φ : EuclideanFieldTheory m I X) (Ψ : EuclideanFieldTheory n I X)
    (B : EuclideanBordism I X S) {k : ℕ} (φ : B.Frame T k) :
    ((tensorProduct Φ Ψ).valueSection B).coeff φ =
      ((-1 : ℝ) ^ (m * n * (k.choose 2 : ℕ))) •
        ((Φ.valueSection B).coeff φ * (Ψ.valueSection B).coeff φ) := by
  refine Eq.trans (congrArg List.prod (congrArg List.ofFn (funext fun i => ?_)))
    (SuperCommAlgebra.prod_ofFn_mul _ _ (fun i => Φ.parity_onPath (B.path φ i)) fun i =>
      Ψ.parity_onPath (B.path φ i))
  exact (Φ.exists_onPath_eq_mul Ψ).choose_spec _

end FurtherTheorems.StolzTeichner
