/-
Maps which respect the exchange of two copies of strips.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyExchange

/-!
# Maps which respect the exchange of two copies

## Main result

* `FurtherProofs.InstantonKnot.copiesExchange_comp_diagonal`: maps between the values of two
  copies which respect all parts of an exchange of the copies respect the exchange.
-/

open ContinuousLinearMap (adjoint)

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem exchange_comp_diagonal {H H' K K' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] [CompleteSpace K'] {w : H →L[ℝ] H}
    {w' : H' →L[ℝ] H'} {a : H →L[ℝ] H'} {w₀ : K →L[ℝ] K} {w₀' : K' →L[ℝ] K'} {a₀ : K →L[ℝ] K'}
    {X : H →L[ℝ] K} {X' : H' →L[ℝ] K'} (hw : w₀ ∘L X = X ∘L w) (hw' : w₀' ∘L X' = X' ∘L w')
    (ha : a₀ ∘L X = X' ∘L a) (ha' : adjoint a₀ ∘L X' = X ∘L adjoint a) :
    exchange w₀ w₀' a₀ ∘L blockTerm X 0 0 X' = blockTerm X 0 0 X' ∘L exchange w w' a := by
  rw [exchange, exchange, blockTerm_comp, blockTerm_comp]
  simp [hw, hw', ha, ha']

variable {H S H' S' H₀ S₀ H₀' S₀' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] [CompleteSpace S'] [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [CompleteSpace H₀] [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [CompleteSpace S₀]
  [NormedAddCommGroup H₀'] [InnerProductSpace ℝ H₀'] [CompleteSpace H₀'] [NormedAddCommGroup S₀']
  [InnerProductSpace ℝ S₀'] [CompleteSpace S₀']

/-- **Maps between the values** of two copies which respect the exchange of the copies. -/
theorem copiesExchange_comp_diagonal {w : H →L[ℝ] H} {w' : H' →L[ℝ] H'} {a : H →L[ℝ] H'}
    {k : S →L[ℝ] S} {k' : S' →L[ℝ] S'} {e : S →L[ℝ] S'} {w₀ : H₀ →L[ℝ] H₀} {w₀' : H₀' →L[ℝ] H₀'}
    {a₀ : H₀ →L[ℝ] H₀'} {k₀ : S₀ →L[ℝ] S₀} {k₀' : S₀' →L[ℝ] S₀'} {e₀ : S₀ →L[ℝ] S₀'}
    {A : H →L[ℝ] H₀} {A' : H' →L[ℝ] H₀'} {X : S →L[ℝ] S₀} {X' : S' →L[ℝ] S₀'}
    (hw : w₀ ∘L A = A ∘L w) (hw' : w₀' ∘L A' = A' ∘L w') (ha : a₀ ∘L A = A' ∘L a)
    (ha' : adjoint a₀ ∘L A' = A ∘L adjoint a) (hk : k₀ ∘L X = X ∘L k) (hk' : k₀' ∘L X' = X' ∘L k')
    (he : e₀ ∘L X = X' ∘L e) (he' : adjoint e₀ ∘L X' = X ∘L adjoint e) :
    copiesExchange w₀ w₀' a₀ k₀ k₀' e₀ ∘L blockTerm (blockTerm A 0 0 X) 0 0 (blockTerm A' 0 0 X') =
      blockTerm (blockTerm A 0 0 X) 0 0 (blockTerm A' 0 0 X') ∘L copiesExchange w w' a k k' e := by
  refine exchange_comp_diagonal ?_ ?_ ?_ ?_ <;>
    simp only [adjoint_blockTerm, blockTerm_comp, map_zero, ContinuousLinearMap.comp_zero,
      ContinuousLinearMap.zero_comp, add_zero, zero_add, hw, hw', ha, ha', hk, hk', he, he']

end FurtherProofs.InstantonKnot
