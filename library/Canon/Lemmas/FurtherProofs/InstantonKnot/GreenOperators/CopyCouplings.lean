/-
Couplings of paths in two copies of two Hilbert spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TwoCopies

/-!
# Couplings of two copies

The paths in two Hilbert spaces are coupled, in two copies. Both couplings beside each other are a
term of the operators for both copies.

## Main results

* `FurtherProofs.InstantonKnot.lpPairs_pathCoupling`: the values of both couplings.
* `FurtherProofs.InstantonKnot.greenSum_coupledOperator`: the operators for both copies.
-/

open ContinuousLinearMap MeasureTheory
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- Sums and products of operators beside each other. -/
private theorem greenSum_add_smul_comp {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (A B G : PathOperator H) (A' B' G' : PathOperator H') (κ : ℝ) :
    greenSum (A + κ • B ∘L G) (A' + κ • B' ∘L G') =
      greenSum A A' + κ • greenSum B B' ∘L greenSum G G' := by
  refine ContinuousLinearMap.ext fun f => (lpProd H H' volume).injective ?_
  have h1 : (greenSum A A' + κ • greenSum B B' ∘L greenSum G G') f =
    greenSum A A' f + κ • greenSum B B' (greenSum G G' f) := rfl
  rw [h1, map_add, map_smul, lpProd_greenSum, lpProd_greenSum, lpProd_greenSum, lpProd_greenSum]
  generalize lpProd H H' volume f = p
  rfl

universe u v

variable {H₁ H₂ : Type u} {H₃ H₄ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃] [NormedAddCommGroup H₄]
  [InnerProductSpace ℝ H₄] [CompleteSpace H₄]

/-- The values of two couplings beside each other. -/
theorem lpPairs_pathCoupling (N₁ N₁' : SquarePaths H₁ →L[ℝ] SquarePaths H₂)
    (N₃ N₃' : SquarePaths H₃ →L[ℝ] SquarePaths H₄)
    (f : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))) :
    lpPairs H₁ H₂ H₃ H₄ (greenSum (pathCoupling N₁ N₁') (pathCoupling N₃ N₃') f) =
      ((-adjoint N₁' (lpPairs H₁ H₂ H₃ H₄ f).1.2, N₁ (lpPairs H₁ H₂ H₃ H₄ f).1.1),
        -adjoint N₃' (lpPairs H₁ H₂ H₃ H₄ f).2.2, N₃ (lpPairs H₁ H₂ H₃ H₄ f).2.1) := by
  refine (congrArg ((lpProd H₁ H₂ volume).prodCongr (lpProd H₃ H₄ volume))
    (lpProd_greenSum (R := pathCoupling N₁ N₁') (R' := pathCoupling N₃ N₃') f)).trans ?_
  exact Prod.ext ((lpProd H₁ H₂ volume).apply_symm_apply _)
    ((lpProd H₃ H₄ volume).apply_symm_apply _)

/-- Two coupled operators beside each other are coupled. -/
theorem greenSum_coupledOperator {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
    {R₃ : PathOperator H₃} {R₄ : PathOperator H₄} {N₁ N₁' : SquarePaths H₁ →L[ℝ] SquarePaths H₂}
    {N₃ N₃' : SquarePaths H₃ →L[ℝ] SquarePaths H₄} {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁}
    {b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂} {b₃ : ℝ →ᵇ H₃ →L[ℝ] H₃} {b₄ : ℝ →ᵇ H₄ →L[ℝ] H₄} {κ : ℝ} :
    greenSum (coupledOperator R₁ R₂ N₁ N₁' b₁ b₂ κ) (coupledOperator R₃ R₄ N₃ N₃' b₃ b₄ κ) =
      greenSum (greenSum (greenOperator R₁ b₁) (greenOperator (adjoint R₂) (adjointTerm b₂)))
          (greenSum (greenOperator R₃ b₃) (greenOperator (adjoint R₄) (adjointTerm b₄))) +
        κ • greenSum (pathCoupling N₁ N₁') (pathCoupling N₃ N₃') ∘L
          greenSum (greenSum R₁ (adjoint R₂)) (greenSum R₃ (adjoint R₄)) :=
  greenSum_add_smul_comp _ _ _ _ _ _ κ

end FurtherProofs.InstantonKnot
