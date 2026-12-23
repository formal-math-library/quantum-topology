/-
The Kontsevich integral is the tensor functor with the printed values on the elementary q-tangles.
-/
import Canon.Lemmas.FurtherNotions.QTangleFunctor.Determined
import Canon.Lemmas.FurtherNotions.QTangleFunctor.Values

/-!
# The Kontsevich integral of q-tangles as a tensor functor

## Main results

* `FurtherNotions.forall_eq_qTangleIntegral_iff`: the Kontsevich integral of framed q-tangles is the
  only tensor functor with the printed values on the elementary q-tangles.
-/

namespace FurtherNotions

/-- **The Kontsevich integral of framed q-tangles is the tensor functor with the printed values on
the elementary q-tangles**, and there is no other one. -/
theorem forall_eq_qTangleIntegral_iff {K : Type*} [Field K] [Algebra ℚ K]
    {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) {F : QTangleFunction K} :
    (∀ {X : Type} [Fintype X] [DecidableEq X] {a c : ℕ} (e : X ≃ Fin a ⊕ Fin c)
      (L : FramedParenthesizedTangleB a c), F e L = qTangleIntegral hφ e L) ↔
        IsTensorFunctor @F ∧ HasElementaryValues φ @F := by
  refine ⟨fun h => ?_, fun ⟨hF, hF'⟩ _ _ _ _ _ e L => hF.eq_of_hasElementaryValues
    (isTensorFunctor_qTangleIntegral hφ) hF' (hasElementaryValues_qTangleIntegral hφ) e L⟩
  obtain rfl : @F = fun {X} [Fintype X] [DecidableEq X] {a c} => qTangleIntegral hφ := by
    funext X _ _ a c e L
    exact h e L
  exact ⟨isTensorFunctor_qTangleIntegral hφ, hasElementaryValues_qTangleIntegral hφ⟩

end FurtherNotions
