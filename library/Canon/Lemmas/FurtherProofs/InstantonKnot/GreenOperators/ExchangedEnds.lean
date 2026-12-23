/-
Coupled operators on two copies which agree with known ones on a part of the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AgreeingEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangeMaps

/-!
# The exchange of two copies and operators which agree on a part of the slice

## Main result

* `FurtherProofs.InstantonKnot.AreBoundedEnds.arePartnerPaths_copiesExchange`: coupled operators
  on two copies which agree with known ones where the copies are exchanged.
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory
open private termSum_eq_blockTerm from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyExchange

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

variable {H S S₀ H' S' S₀' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [CompleteSpace S₀] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  [CompleteSpace S'] [NormedAddCommGroup S₀'] [InnerProductSpace ℝ S₀'] [CompleteSpace S₀']
  {R : PathOperator H} {R' : PathOperator H'} {G : PathOperator S}
  {G₀ : PathOperator S₀} {G' : PathOperator S'} {G₀' : PathOperator S₀'} {X : S →L[ℝ] S₀}
  {X' : S' →L[ℝ] S₀'} {Z : S₀ →L[ℝ] S} {Z' : S₀' →L[ℝ] S'} {θ γ : S →L[ℝ] S} {θ' γ' : S' →L[ℝ] S'}
  {s₀ : CoupledEnd H S₀} {s₀' : CoupledEnd H' S₀'} {a b c ε m M κ : ℝ} {w : H →L[ℝ] H}
  {w' : H' →L[ℝ] H'} {A : H →L[ℝ] H'} {k : S →L[ℝ] S} {k' : S' →L[ℝ] S'} {e : S →L[ℝ] S'}
  {k₀ : S₀ →L[ℝ] S₀} {k₀' : S₀' →L[ℝ] S₀'} {e₀ : S₀ →L[ℝ] S₀'}
  {C : Copies H S H' S' →L[ℝ] Copies H S H' S'} {C₀ : Copies H S₀ H' S₀' →L[ℝ] Copies H S₀ H' S₀'}

/-- **Coupled operators on two copies** which agree with known ones where the copies are exchanged
become complex linear beside each other. -/
theorem AreBoundedEnds.arePartnerPaths_copiesExchange
    (hs : AreBoundedEnds M R G₀ R' G₀' (copiesExchange w w' A k₀ k₀' e₀) C₀ κ s₀ s₀')
    (h : s₀.AgreesOff G G₀ X Z θ γ c ε) (h' : s₀'.AgreesOff G' G₀' X' Z' θ' γ' c ε) (ha : a ≠ 0)
    (hb : b ≠ 0) (hR : IsStatic a R) (hR' : IsStatic a R') (hG : IsStatic b G) (hG' : IsStatic b G')
    (hG₀ : IsStatic b G₀) (hG₀' : IsStatic b G₀')
    (hJ : IsCopiesStructure R G R' G' (copiesExchange w w' A k k' e) C)
    (hJ₀ : IsCopiesStructure R G₀ R' G₀' (copiesExchange w w' A k₀ k₀' e₀) C₀)
    (hi : (greenOperator R (.const ℝ s₀.β₁)).IsInvertible)
    (hi' : (greenOperator R' (.const ℝ s₀'.β₁)).IsInvertible)
    (hγs : adjoint γ = γ) (hγs' : adjoint γ' = γ')
    (hγ : (greenOperator G (.const ℝ γ)).IsInvertible)
    (hγ' : (greenOperator G' (.const ℝ γ')).IsInvertible)
    (hk : k₀ ∘L X = X ∘L k) (hk' : k₀' ∘L X' = X' ∘L k') (he : e₀ ∘L X = X' ∘L e)
    (he' : adjoint e₀ ∘L X' = X ∘L adjoint e) (hθ : k ∘L θ = θ ∘L k) (hθ' : k' ∘L θ' = θ' ∘L k')
    (hθe : e ∘L θ = θ' ∘L e) (hθe' : adjoint e ∘L θ' = θ ∘L adjoint e) (hm₀ : 0 ≤ m)
    (hm : ∀ x, ‖termSum (termSum 0 θ) (termSum 0 θ') ((termSum (termSum s₀.β₁ γ)
      (termSum s₀'.β₁ γ') - conjugateTerm (copiesExchange w w' A k k' e) C
        (termSum (termSum s₀.β₁ γ) (termSum s₀'.β₁ γ'))) x)‖ ≤
          m * ‖termSum (termSum 0 θ) (termSum 0 θ') x‖)
    (hM : 0 ≤ M) (hκ : |κ| ≤ M) (hc : 1 ≤ c) (hε₀ : 0 ≤ ε) (hεm : ε * m ≤ 1)
    (hε : 16 * c ^ 3 * (M + 1) ^ 2 * ε ≤ 1) :
    ArePartnerPaths (greenSum R G) (greenSum R' G') (copiesExchange w w' A k k' e) C
      ((s₀.changed Z γ).path κ) ((s₀'.changed Z' γ').path κ) := by
  refine hs.arePartnerPaths h h' ha hb hR hR' hG hG' hG₀ hG₀' hJ hJ₀ hi hi' (by rwa [hγs])
    (by rwa [hγs']) (copiesExchange_comp_diagonal rfl rfl rfl rfl hk hk' he he') ?_ hm₀
    (by rwa [hγs, hγs']) hM hκ hc hε₀ hεm hε
  rw [termSum_eq_blockTerm, termSum_eq_blockTerm, termSum_eq_blockTerm]
  exact (copiesExchange_comp_diagonal (by simp) (by simp) (by simp) (by simp) hθ hθ' hθe
    hθe').symm

end FurtherProofs.InstantonKnot
