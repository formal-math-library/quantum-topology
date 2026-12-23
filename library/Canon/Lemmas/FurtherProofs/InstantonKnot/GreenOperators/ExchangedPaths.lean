/-
Complex structures which exchange parts of two copies, on paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangeStructure

/-!
# Paths which are exchanged

Two pairs of Hilbert spaces are exchanged by a complex structure which respects the pairs. We give
its values on square integrable paths.

## Main result

* `FurtherProofs.InstantonKnot.exchange_compLpL`: **the values.**
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem zero_compLpL_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : SquarePaths E) :
    (0 : E →L[ℝ] F).compLpL 2 volume f = 0 := by
  simpa using add_compLpL_apply (0 : E →L[ℝ] F) 0 f

variable {S H S' H' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

private theorem blockTerm_compLpL (a : S →L[ℝ] S') (A : H →L[ℝ] H') (x : SquarePaths S)
    (v : SquarePaths H) : (blockTerm a 0 0 A).compLpL 2 volume ((lpProd S H volume).symm (x, v)) =
      (lpProd S' H' volume).symm (a.compLpL 2 volume x, A.compLpL 2 volume v) := by
  refine (lpProd S' H' volume).injective ?_
  rw [lpProd_blockTerm, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, zero_compLpL_apply, zero_compLpL_apply, add_zero,
    zero_add]

variable [CompleteSpace S] [CompleteSpace H] [CompleteSpace S'] [CompleteSpace H']
  {w : S →L[ℝ] S} {w' : S' →L[ℝ] S'} {a : S →L[ℝ] S'} {K : H →L[ℝ] H} {K' : H' →L[ℝ] H'}
  {A : H →L[ℝ] H'}

/-- **The values** of a complex structure which exchanges the first parts of two pairs, and their
second parts. -/
theorem exchange_compLpL {x y : SquarePaths S} {x' y' : SquarePaths S'} {v u : SquarePaths H}
    {v' u' : SquarePaths H'} (h₁ : w.compLpL 2 volume x - (adjoint a).compLpL 2 volume x' = y)
    (h₁' : a.compLpL 2 volume x + w'.compLpL 2 volume x' = y')
    (h₂ : K.compLpL 2 volume v - (adjoint A).compLpL 2 volume v' = u)
    (h₂' : A.compLpL 2 volume v + K'.compLpL 2 volume v' = u') :
    (exchange (blockTerm w 0 0 K) (blockTerm w' 0 0 K') (blockTerm a 0 0 A)).compLpL 2 volume
        ((lpProd _ _ volume).symm ((lpProd S H volume).symm (x, v),
          (lpProd S' H' volume).symm (x', v'))) =
      (lpProd _ _ volume).symm ((lpProd S H volume).symm (y, u),
        (lpProd S' H' volume).symm (y', u')) := by
  refine (lpProd _ _ volume).injective ?_
  rw [exchange, adjoint_blockTerm, map_zero, map_zero, lpProd_blockTerm,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, neg_compLpL,
    blockTerm_compLpL, blockTerm_compLpL, blockTerm_compLpL, blockTerm_compLpL, ← map_neg,
    ← map_add, ← map_add]
  simp [← h₁, ← h₁', ← h₂, ← h₂', sub_eq_add_neg]

end FurtherProofs.InstantonKnot
