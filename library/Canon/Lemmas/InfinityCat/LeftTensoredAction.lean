/-
The action of a left-tensored infinity-category.
-/
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionFormula

/-!
# The action functors of a left-tensored infinity-category

A left-tensored infinity-category has an action functor, and the action functors are exactly the
functors naturally equivalent to it.

See more: Lurie, *Higher algebra*, 4.2.1.

## Main results

* `InfinityCat.IsLeftTensored.exists_isActionFunctor_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet FurtherTheory

namespace InfinityCat.IsLeftTensored

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The action functors of a left-tensored infinity-category are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isActionFunctor (h : IsLeftTensored p r) {T T'}
    (hT : IsActionFunctor p r T) (hT' : IsActionFunctor p r T') : AreNaturallyEquivalent T T' := by
  obtain ⟨F, D, hF, hD, e⟩ := hT
  obtain ⟨F', D', hF', hD', e'⟩ := hT'
  have hc := h.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨F₀, hF₀, hE⟩ := h.segal 1
  rw [← ModuleAlong.edgeOf_δ_zero] at hF₀
  have k := ((hF₀.areNaturallyEquivalent hc rfl hF).lift
    (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌))).comp_right T
  have k' := ((hF₀.areNaturallyEquivalent hc rfl hF').lift
    (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌))).comp_right T'
  exact hE.cancel_left ((k.trans e.symm).trans
    ((hD.areNaturallyEquivalent hc rfl hD').trans (e'.trans k'.symm)))

/-- **A left-tensored infinity-category has an action functor**, and the action functors are exactly
the functors naturally equivalent to it. -/
theorem exists_isActionFunctor_iff (h : IsLeftTensored p r) :
    ∃ T, ∀ T', IsActionFunctor p r T' ↔ AreNaturallyEquivalent T T' := by
  obtain ⟨T, hT⟩ := ModuleAlong.exists_isActionFunctor h
  have := h.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre _ _
  refine ⟨T, fun T' => ⟨h.areNaturallyEquivalent_of_isActionFunctor hT, fun e => ?_⟩⟩
  obtain ⟨F, D, hF, hD, e'⟩ := hT
  exact ⟨F, D, hF, hD, e'.trans (e.comp_left _)⟩

end InfinityCat.IsLeftTensored
