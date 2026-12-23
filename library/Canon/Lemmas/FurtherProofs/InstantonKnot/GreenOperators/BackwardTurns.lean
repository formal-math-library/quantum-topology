/-
Turns of the values for operators on paths which are read backwards.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedValues

/-!
# Turns read backwards

If isomorphisms of the values of paths commute with the inverse of a Green operator up to a bounded
term, then the same isomorphisms, read backwards, do so for the opposite operator.

## Main results

* `FurtherProofs.InstantonKnot.IsTurn.backward`: turns.
* `FurtherProofs.InstantonKnot.IsTurnPath.backward`: **paths of turns.**
-/

open MeasureTheory
open FloerAnalysis (fibreMul coeFn_fibreMul)
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}

section Turn

variable {γ c γ' c' : ℝ →ᵇ H →L[ℝ] H}

/-- Terms read backwards. -/
private theorem backwardPath_fibreMul (h : ∀ t, γ' t = γ (-t)) (f : SquarePaths H) :
    fibreMul volume 2 γ' (backwardPath f) = backwardPath (fibreMul volume 2 γ f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul γ' (backwardPath f), coeFn_backwardPath f,
    coeFn_backwardPath (fibreMul volume 2 γ f),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (coeFn_fibreMul γ f)]
    with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, h]

private theorem comm_backward (hγ : ∀ t, γ' t = γ (-t)) (hc : ∀ t, c' t = -c (-t))
    (h : ∀ f, fibreMul volume 2 γ (R f) = R (fibreMul volume 2 γ f + fibreMul volume 2 c (R f)))
    (f : SquarePaths H) : fibreMul volume 2 γ' (oppositeOperator R f) = oppositeOperator R
      (fibreMul volume 2 γ' f + fibreMul volume 2 c' (oppositeOperator R f)) := by
  obtain ⟨g, rfl⟩ : ∃ g, f = -backwardPath g := ⟨-backwardPath f, by simp⟩
  have h1 : ∀ t, (-c') t = c (-t) := fun t => (congrArg Neg.neg (hc t)).trans (neg_neg _)
  have h2 := backwardPath_fibreMul h1 (R g)
  rw [map_neg, neg_apply, neg_eq_iff_eq_neg] at h2
  rw [oppositeOperator_neg_backwardPath, backwardPath_fibreMul hγ, h, h2, map_neg,
    backwardPath_fibreMul hγ, ← neg_add, ← map_add, oppositeOperator_neg_backwardPath]

/-- Turns read backwards are **turns for the opposite operator**. -/
theorem IsTurn.backward (h : IsTurn R γ c) (hγ : ∀ t, γ' t = γ (-t)) (hc : ∀ t, c' t = -c (-t)) :
    IsTurn (oppositeOperator R) γ' c' where
  comm := comm_backward hγ hc h.comm
  exists_inverse := by
    obtain ⟨κ, d, h1, h2, h3, h4⟩ := h.exists_inverse
    refine ⟨κ.compContinuous ⟨Neg.neg, continuous_neg⟩, -d.compContinuous ⟨Neg.neg, continuous_neg⟩,
      fun t => ?_, fun t => ?_, fun t => ?_, comm_backward (fun _ => rfl) (fun _ => rfl) h4⟩
    · exact (hγ t).symm ▸ h1 (-t)
    · exact (hγ t).symm ▸ h2 (-t)
    · have h5 := congrArg Neg.neg (h3 (-t))
      rw [neg_add, neg_zero] at h5
      rw [hγ, hc, ContinuousLinearMap.neg_comp]
      rw [← ContinuousLinearMap.comp_neg] at h5
      exact h5

end Turn

variable {γ c γ' c' : unitInterval → ℝ →ᵇ H →L[ℝ] H}
  {g₀ g₁ : unitInterval → (H →L[ℝ] H) × (H →L[ℝ] H)}

/-- Bounded paths read backwards. -/
private theorem continuous_of_neg {b b' : unitInterval → ℝ →ᵇ H →L[ℝ] H} (hb : Continuous b)
    (h : ∀ z t, b' z t = b z (-t)) : Continuous b' := by
  have h1 : b' = fun z => (b z).compContinuous ⟨Neg.neg, continuous_neg⟩ :=
    funext fun z => BoundedContinuousFunction.ext (h z)
  rw [h1]
  exact (BoundedContinuousFunction.lipschitz_compContinuous _).continuous.comp hb

/-- **Paths of turns** for the opposite operator. -/
theorem IsTurnPath.backward {σ σ' : ℝ} (h : IsTurnPath σ R γ c g₀ g₁) (hσ : σ' = -σ)
    (hγ : ∀ z t, γ' z t = γ z (-t)) (hc : ∀ z t, c' z t = -c z (-t)) :
    IsTurnPath σ' (oppositeOperator R) γ' c' (fun z => ((g₀ z).1, -(g₀ z).2))
      fun z => ((g₁ z).1, -(g₁ z).2) := by
  have h1 (z : unitInterval) : (fun t => (γ' z (σ' * t), c' z (σ' * t))) = fun t =>
      (γ z (σ * t), -c z (σ * t)) := funext fun t => by rw [hγ, hc, hσ, neg_mul, neg_neg]
  have h2 : Continuous fun p : (H →L[ℝ] H) × (H →L[ℝ] H) => (p.1, -p.2) := by fun_prop
  refine ⟨continuous_of_neg h.continuous hγ, ?_, ?_, ?_, fun z =>
    (h.isTurn z).backward (hγ z) (hc z), fun z => h1 z ▸ (h2.tendsto _).comp (h.tendsto_atBot z),
    fun z => h1 z ▸ (h2.tendsto _).comp (h.tendsto_atTop z)⟩
  · have h3 : Continuous fun z => -c' z := continuous_of_neg h.continuous_term fun z t =>
      (congrArg Neg.neg (hc z t)).trans (neg_neg _)
    have h4 : c' = fun z => - -c' z := funext fun z => (neg_neg _).symm
    rw [h4]
    exact h3.neg
  · exact BoundedContinuousFunction.ext fun t => (hγ 0 t).trans (DFunLike.congr_fun h.apply_zero _)
  · exact BoundedContinuousFunction.ext fun t => (hc 0 t).trans
      ((congrArg Neg.neg (DFunLike.congr_fun h.term_zero (-t))).trans neg_zero)

end FurtherProofs.InstantonKnot
