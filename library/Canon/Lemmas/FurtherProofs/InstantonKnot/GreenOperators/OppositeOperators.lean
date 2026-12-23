/-
Operators over a line which is read in the other direction, with the other sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Adjoint
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BackwardPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum

/-!
# Opposite operators over a line

If the time runs backwards, an operator of first order over a line changes the sign of the time
derivative.  Its negative has this derivative again, and the opposite operators over the slices.  In
terms of Green operators, `R` becomes `-R` on the paths which are read backwards, and the operators
`1 + b R` with their coherent signs stay the same.

## Main definition

* `FurtherProofs.InstantonKnot.oppositeOperator R`: the opposite Green operator.

## Main results

* `FurtherProofs.InstantonKnot.IsGreenLine.opposite`: **coherent signs** of opposite operators.
* `FurtherProofs.InstantonKnot.greenOperator_adjoint_oppositeOperator`: their adjoints.
-/

open scoped BoundedContinuousFunction RealInnerProductSpace
open Filter MeasureTheory Set Topology
open ContinuousLinearMap (adjoint)
open FloerAnalysis (fibreMul)
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {b b' : ℝ →ᵇ H →L[ℝ] H}

/-- The Green operator `R` for the other direction of the time and the other sign of the operators
over the line. -/
def oppositeOperator (R : PathOperator H) : PathOperator H := -backwardOperator R

variable (R) in
/-- Values of opposite operators. -/
theorem oppositeOperator_neg_backwardPath (f : SquarePaths H) :
    oppositeOperator R (-backwardPath f) = backwardPath (R f) := by
  have h1 : oppositeOperator R (-backwardPath f) =
      -backwardPath (R (backwardPath (-backwardPath f))) := rfl
  rw [h1, map_neg, backwardPath_backwardPath, map_neg, map_neg, neg_neg]

/-- Two signs in an operator `1 + b R`. -/
private theorem greenOperator_neg_neg (R : PathOperator H) (b : ℝ →ᵇ H →L[ℝ] H) :
    greenOperator (-R) (-b) = greenOperator R b := by
  rw [greenOperator, greenOperator, map_neg, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_neg, neg_neg]

/-- The operators `1 + b R` in the other direction of the time. -/
theorem greenOperator_oppositeOperator (h : ∀ t, b' t = -b (-t)) :
    greenOperator (oppositeOperator R) b' = backwardOperator (greenOperator R b) := by
  have h1 : ∀ t, (-b') t = b (-t) := fun t => (congrArg Neg.neg (h t)).trans (neg_neg _)
  rw [backwardOperator_greenOperator h1, ← greenOperator_neg_neg (backwardOperator R), neg_neg,
    oppositeOperator]

/-- **Opposite Green operators.** -/
theorem IsGreen.opposite (hR : IsGreen R) : IsGreen (oppositeOperator R) where
  exists_norm_sub_le := by
    refine hR.backward.exists_norm_sub_le.imp fun C h θ c s hθ h1 hs f => ?_
    refine Eq.trans_le ?_ (h θ c s hθ h1 hs f)
    have h2 (x : SquarePaths H) : oppositeOperator R x = -backwardOperator R x := rfl
    rw [h2, h2, map_neg, ← neg_sub', norm_neg]
  mem_approximable {θ} hθ := by
    have h1 := neg_mem (hR.backward.mem_approximable hθ)
    rwa [← ContinuousLinearMap.comp_neg] at h1

/-- Two signs in the operators with given limits. -/
private theorem greenHull_neg_neg (σ : ℝ) (R : PathOperator H) (β₀ β₁ : H →L[ℝ] H) :
    greenHull σ (-R) (-β₀) (-β₁) = greenHull σ R β₀ β₁ := by
  refine congrArg hull (ext fun K => ⟨fun ⟨b, h₀, h₁, hK⟩ => ⟨-b, ?_, ?_, ?_⟩,
    fun ⟨b, h₀, h₁, hK⟩ => ⟨-b, h₀.neg, h₁.neg, ?_⟩⟩)
  · simpa using h₀.neg
  · simpa using h₁.neg
  · rw [hK, ← greenOperator_neg_neg, neg_neg]
  · rw [hK, greenOperator_neg_neg]

section Complete

variable [CompleteSpace H]

/-- **Coherent signs** of opposite operators. -/
theorem IsGreenLine.opposite {σ σ' : ℝ} {hσ : σ * σ = 1} {hσ' : σ' * σ' = 1} (hσσ' : σ' = -σ)
    {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
    {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)} (h : IsGreenLine hσ R β τ) :
    IsGreenLine hσ' (oppositeOperator R) (fun s => -β s) fun s t =>
      (τ s t).carried backwardPath.toContinuousLinearEquiv
        backwardPath.toContinuousLinearEquiv := by
  obtain ⟨h1, h2, h3⟩ := h.backward (hσ' := hσ') hσσ'
  refine ⟨h.isGreen.opposite, fun s => ?_, ?_⟩
  · have h4 : (.const ℝ (-β s) : ℝ →ᵇ H →L[ℝ] H) = -.const ℝ (β s) := rfl
    rw [h4, oppositeOperator, greenOperator_neg_neg]
    exact h2 s
  · simp only [oppositeOperator, greenHull_neg_neg]
    exact h3

variable (R) in
/-- The adjoint of an opposite Green operator. -/
theorem adjoint_oppositeOperator : adjoint (oppositeOperator R) = oppositeOperator (adjoint R) := by
  have h1 (f g : SquarePaths H) : ⟪backwardPath f, g⟫ = ⟪f, backwardPath g⟫ := by
    rw [← backwardPath.inner_map_map f, backwardPath_backwardPath]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  have h2 (R : PathOperator H) (f : SquarePaths H) :
      oppositeOperator R f = -backwardPath (R (backwardPath f)) := rfl
  rw [h2, h2, inner_neg_left, inner_neg_right, h1, ContinuousLinearMap.adjoint_inner_left, h1]

/-- **The adjoints** of opposite operators. -/
theorem greenOperator_adjoint_oppositeOperator (h : ∀ t, b' t = -b (-t)) :
    greenOperator (adjoint (oppositeOperator R)) (adjointTerm b') =
      backwardOperator (greenOperator (adjoint R) (adjointTerm b)) := by
  rw [adjoint_oppositeOperator]
  exact greenOperator_oppositeOperator fun t => (congrArg adjoint (h t)).trans (map_neg adjoint _)

end Complete

end FurtherProofs.InstantonKnot
