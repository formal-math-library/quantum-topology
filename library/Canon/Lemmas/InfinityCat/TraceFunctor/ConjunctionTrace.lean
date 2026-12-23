import Canon.Lemmas.InfinityCat.HochschildTrace.Unique
import Canon.Lemmas.InfinityCat.TraceFunctor.Conjunction
import Canon.Lemmas.InfinityCat.TraceFunctor.Unique

/-!
# The trace of the truth values

The functor that exhibits the trace of the truth values takes two truth values to their conjunction.

## Main results

* `InfinityCat.IsConeFunctor.exists_conjunction`
-/

open CategoryTheory SSet Simplicial Limits Opposite FurtherTheory
open InfinityCat.Conjunction (Truth all all_app_zero nerve_hom_ext)

noncomputable section

namespace InfinityCat

variable {c : nerve (Join (DeltaN.{1} 1)ᵒᵖ (Fin 1)) ⟶ NFin.{1}} {A M N T : SSet.{0}}
  {p : A ⟶ NDelta.{0} 1} {r : M ⟶ A} {l : N ⟶ A} {P : pullback r l ⟶ T}

/-- **The functor that exhibits the trace of the truth values** takes two truth values to their
conjunction. -/
theorem IsConeFunctor.exists_conjunction
    (h : IsConeFunctor (c ≫ Conjunction.sectionMap.{0, 0}) p r l P)
    (hc : IsHochschildTrace (𝟙 NFin.{1}) AssociativeCut.forgetMap c) :
    ∃ (j : piSSet (fun _ : Fin 2 ↦ nerve Truth.{0}) ⟶
        (fibre (barToBase p r l) (nerveEquiv.symm (op ⟨fun _ ↦ ⦋0⦌⟩)) : SSet.{0}))
      (e : T ⟶ nerve Truth.{0}),
      IsEquivalence j ∧ IsEquivalence e ∧ j ≫ (fibre _ _).ι ≫ P ≫ e = all := by
  obtain ⟨e, he, h⟩ := h.exists_leg_of_areNaturallyEquivalent
    ((TrivialTrace.isHochschildTrace_cone.areNaturallyEquivalent hc).comp_right _)
  obtain ⟨j, hj, h⟩ := h _ (barLegEdge (op ⟨fun _ ↦ ⦋0⦌⟩))
  let π := piSSetProj (X := fun _ : Fin 1 ↦ nerve Truth.{0}) 0
  have : IsIso π := isIso_piSSetProj _
  have : Quasicategory (piSSet fun _ : Fin 1 ↦ nerve Truth.{0}) := he.2.1
  refine ⟨j, e ≫ π, hj, he.comp (isEquivalence_of_isIso π), ?_⟩
  have h₁ := eq_of_areNaturallyEquivalent_nerve (J := Truth.{0}) (fun _ _ i ↦
    le_antisymm (leOfHom i.hom) (leOfHom i.inv)) (h.comp_right π)
  refine h₁.trans (nerve_hom_ext fun v ↦
    nerveEquiv.injective (ULift.ext _ _ (Bool.eq_iff_iff.2 ?_)))
  refine Iff.trans (all_app_zero (ι := {i : Fin 2 // (some 0 : Option (Fin 1)) = some 0})
    fun i ↦ v i.1) (Iff.trans ?_ (all_app_zero v).symm)
  exact ⟨fun h i ↦ h ⟨i, rfl⟩, fun h i ↦ h i.1⟩

end InfinityCat
