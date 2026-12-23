/-
Turns of operators over a line which is read in the other direction.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedLimits

/-!
# Turns of opposite operators

If the time runs backwards, maps of the values which do not depend on the time are turns of the
opposite operators.  The signs which they keep are still kept, and complex signs stay complex.

## Main results

* `FurtherProofs.InstantonKnot.IsTurn.opposite`: turns of opposite operators.
* `FurtherProofs.InstantonKnot.KeepsGreenSigns.opposite`: **signs which a turn keeps.**
* `FurtherProofs.InstantonKnot.IsComplexFor.opposite`: complex structures of opposite operators.
* `FurtherProofs.InstantonKnot.IsComplexFor.isMultiple_complexSigns_opposite`: **complex signs.**
-/

open MeasureTheory
open private greenHull_neg_neg from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeOperators

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {g c J C β β₀ β₁ : H →L[ℝ] H} {σ σ' : ℝ}
  {τ τ' : BorderFunction (SquarePaths H) (SquarePaths H)}

private theorem compLpL_backwardPath (g : H →L[ℝ] H) (f : SquarePaths H) :
    g.compLpL 2 volume (backwardPath f) = backwardPath (g.compLpL 2 volume f) := by
  refine Lp.ext ?_
  filter_upwards [g.coeFn_compLpL (p := 2) (backwardPath f), coeFn_backwardPath f,
    coeFn_backwardPath (g.compLpL 2 volume f),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (g.coeFn_compLpL (p := 2) f)] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4]

private theorem oppositeOperator_apply (f : SquarePaths H) :
    oppositeOperator R f = -backwardPath (R (backwardPath f)) := rfl

/-- Maps of the values and opposite operators. -/
private theorem HasCommutator.opposite (h : HasCommutator R R g c) :
    HasCommutator (oppositeOperator R) (oppositeOperator R) g (-c) := fun f => by
  have h1 := congrArg backwardPath (h (backwardPath f))
  rw [map_sub, compLpL_backwardPath] at h1
  simp only [oppositeOperator_apply, neg_compLpL, map_neg, neg_neg, compLpL_backwardPath,
    backwardPath_backwardPath]
  rw [← h1, sub_neg_eq_add, neg_sub, neg_add_eq_sub]

/-- **Turns** of opposite operators. -/
theorem IsTurn.opposite (h : IsTurn R (.const ℝ g) (.const ℝ c)) :
    IsTurn (oppositeOperator R) (.const ℝ g) (.const ℝ (-c)) := by
  obtain ⟨h0, g', c', h1, h2, h3, h4⟩ := isTurn_const_iff.1 h
  refine isTurn_const_iff.2 ⟨h0.opposite, g', -c', h1, h2, ?_, h4.opposite⟩
  rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, ← neg_add, h3, neg_zero]

/-- **Complex structures** of opposite operators. -/
theorem IsComplexFor.opposite (h : IsComplexFor R J C) :
    IsComplexFor (oppositeOperator R) J (-C) where
  comp_self := h.comp_self
  comp_comm := by
    rw [ContinuousLinearMap.neg_comp, h.comp_comm, ContinuousLinearMap.comp_neg]
  comm := HasCommutator.opposite h.comm

/-- Complex linear limits of opposite operators. -/
theorem conjugateTerm_neg_neg : conjugateTerm J (-C) (-β) = -conjugateTerm J C β := by
  rw [conjugateTerm, conjugateTerm, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_neg, ← neg_add]

private theorem turnUnknowns_opposite (f : SquarePaths H) :
    turnUnknowns (oppositeOperator R) (.const ℝ g) (.const ℝ (-c)) (backwardPath f) =
      backwardPath (turnUnknowns R (.const ℝ g) (.const ℝ c) f) := by
  have h1 (R : PathOperator H) (c : H →L[ℝ] H) (f : SquarePaths H) :
      turnUnknowns R (.const ℝ g) (.const ℝ c) f =
        g.compLpL 2 volume f + c.compLpL 2 volume (R f) := by
    rw [turnUnknowns_apply, fibreMul_const, fibreMul_const]
  rw [h1, h1, oppositeOperator_apply, neg_compLpL, map_neg, neg_neg, map_add,
    backwardPath_backwardPath, compLpL_backwardPath, compLpL_backwardPath]

/-- Operators with two limits. -/
private theorem corner_carried_mem (hσ : σ' = -σ) {p q : ℕ}
    {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    (hS : corner S ∈ greenHull σ' (oppositeOperator R) (-β₀) (-β₁)) :
    corner (carried backwardPath.toContinuousLinearEquiv.symm
      backwardPath.toContinuousLinearEquiv.symm S) ∈ greenHull σ R β₀ β₁ := by
  rw [oppositeOperator, greenHull_neg_neg] at hS
  exact corner_carried_symm_mem (greenHull_subset_carriedClass_backwardPath hσ hS)

/-- **Signs which a turn keeps** are kept if they are read backwards. -/
theorem KeepsGreenSigns.opposite (h : KeepsGreenSigns σ R g c β₀ β₁ τ τ') (hσ : σ' = -σ) :
    KeepsGreenSigns σ' (oppositeOperator R) g (-c) (-β₀) (-β₁)
      (τ.carried backwardPath.toContinuousLinearEquiv backwardPath.toContinuousLinearEquiv)
      (τ'.carried backwardPath.toContinuousLinearEquiv backwardPath.toContinuousLinearEquiv) := by
  intro p q S S' hS hSi hSS'
  refine h (corner_carried_mem hσ hS) (isInvertible_carried hSi)
    (ContinuousLinearMap.ext fun x => ?_)
  have h1 : (g.compLpL 2 volume (S (backwardPath x.1, x.2)).1, (S (backwardPath x.1, x.2)).2) =
      S' (backwardPath (turnUnknowns R (.const ℝ g) (.const ℝ c) x.1), x.2) := by
    rw [← turnUnknowns_opposite]
    exact DFunLike.congr_fun hSS' (backwardPath x.1, x.2)
  exact Prod.ext ((compLpL_backwardPath g _).trans (congrArg (fun y => backwardPath y.1) h1) :)
    (congrArg Prod.snd h1 :)

variable [CompleteSpace H]

/-- **Complex signs** are read backwards. -/
theorem IsComplexFor.isMultiple_complexSigns_opposite (h : IsComplexFor R J C)
    (hc : IsOperatorClass (greenHull σ R β₀ β₁)) (h₀ : conjugateTerm J C β₀ = β₀)
    (h₁ : conjugateTerm J C β₁ = β₁)
    (hτ : IsMultiple 1 (greenHull σ R β₀ β₁)
      (complexSigns (onUnknowns R J C) (J.compLpL 2 volume)) τ) (hσ : σ' = -σ) :
    IsMultiple 1 (greenHull σ' (oppositeOperator R) (-β₀) (-β₁))
      (complexSigns (onUnknowns (oppositeOperator R) J (-C)) (J.compLpL 2 volume))
      (τ.carried backwardPath.toContinuousLinearEquiv backwardPath.toContinuousLinearEquiv) := by
  have hJ : J.compLpL 2 volume ∘L J.compLpL 2 volume = -.id ℝ (SquarePaths H) :=
    ContinuousLinearMap.ext h.apply_apply
  have hu : onUnknowns R J C ∘L onUnknowns R J C = -.id ℝ (SquarePaths H) :=
    ContinuousLinearMap.ext h.onUnknowns_onUnknowns
  have h1 := complexSigns_carried (𝒟 := greenHull σ' (oppositeOperator R) (-β₀) (-β₁))
    backwardPath.toContinuousLinearEquiv backwardPath.toContinuousLinearEquiv
    hu hJ fun T hT => ?_
  · have h2 : backwardPath.toContinuousLinearEquiv.toContinuousLinearMap ∘L onUnknowns R J C ∘L
        backwardPath.toContinuousLinearEquiv.symm.toContinuousLinearMap =
          onUnknowns (oppositeOperator R) J (-C) := by
      refine ContinuousLinearMap.ext fun f => ?_
      change backwardPath (J.compLpL 2 volume (backwardPath f) +
        C.compLpL 2 volume (R (backwardPath f))) =
          J.compLpL 2 volume f + (-C).compLpL 2 volume (-backwardPath (R (backwardPath f)))
      rw [neg_compLpL, map_neg, neg_neg, map_add, compLpL_backwardPath, compLpL_backwardPath,
        backwardPath_backwardPath]
    have h3 : backwardPath.toContinuousLinearEquiv.toContinuousLinearMap ∘L J.compLpL 2 volume ∘L
        backwardPath.toContinuousLinearEquiv.symm.toContinuousLinearMap = J.compLpL 2 volume := by
      refine ContinuousLinearMap.ext fun f => ?_
      change backwardPath (J.compLpL 2 volume (backwardPath f)) = J.compLpL 2 volume f
      rw [compLpL_backwardPath, backwardPath_backwardPath]
    rw [h2, h3] at h1
    intro p q S hS hSi
    rw [h1 S hS hSi, one_mul]
    exact hτ _ (corner_carried_mem hσ hS) (isInvertible_carried hSi)
  · refine h.isAlmostComplex hc h₀ h₁ ?_
    rw [oppositeOperator, greenHull_neg_neg] at hT
    exact greenHull_subset_carriedClass_backwardPath hσ hT

end FurtherProofs.InstantonKnot
