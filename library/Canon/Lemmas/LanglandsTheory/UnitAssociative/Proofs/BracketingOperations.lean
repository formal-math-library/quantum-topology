import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepTranslations
import Canon.Lemmas.LanglandsTheory.UnitAssociative.ThreePoints

/-!
# The operations of the bracketings of three steps

The maps of parts of the two bracketings of three steps lie over the regroupings of the first two
and of the last two steps, and over the map to the output.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.mk₁_dropFirst_leftSteps`, `mk₁_dropFirst_rightSteps`
* `LanglandsTheory.UnitAssociative.mk₁_toLast_leftSteps`, `mk₁_toLast_rightSteps`
-/

noncomputable section

universe u

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad

namespace LanglandsTheory.UnitAssociative

/-- The parts of a map of operations between equal ones. -/
theorem operation_eqToHom {ρ ρ' : FactorisationOperation.{u + 1}} (h : ρ = ρ') :
    (eqToHom h).pre = eqToHom (congrArg (·.src) h) ∧
      (eqToHom h).post = eqToHom (congrArg (·.tgt) h).symm := by
  subst h
  exact ⟨rfl, rfl⟩

/-- The whole of the bracketing to the right has the operation of three steps at once. -/
theorem toOperation_rightSteps :
    (SubOperation.toOperation rightSteps.{u + 1}).obj (partAtLevel toFinPtd rightSteps.{u + 1}
      (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1)) =
        Translations.stepsOperation.{u} 2 :=
  (toOperation_obj_eq whiskerLeft_bracketings.2
    (x := partAtLevel toFinPtd (ComposableArrows.mk₁ (stepsMap (all 3) (surjective_all 2)))
      (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) (0 : Fin 1))
    rfl rfl rfl HEq.rfl).trans rfl

/-- Forgetting the first operator on the left regroups the first two steps. -/
theorem mk₁_dropFirst_leftSteps :
    ComposableArrows.mk₁ ((SubOperation.toOperation leftSteps.{u + 1}).map
        (dropFirst (π := toFinPtd) (σ := leftSteps) (0 : Fin 1) (le_refl (1 : Fin 3)))) =
      ComposableArrows.mk₁ (regroup.{u} joinFirst surjective_joinFirst) := by
  refine ComposableArrows.ext₁ toOperation_leftSteps rfl (Operation.Hom.ext ?_ ?_)
  · change _ = (eqToHom toOperation_leftSteps.{u}).pre ≫
      stepsMap joinFirst surjective_joinFirst ≫ 𝟙 _
    rw [(operation_eqToHom _).1, Category.comp_id]
    exact (Category.id_comp _).symm
  · change _ = (𝟙 _ ≫ 𝟙 _) ≫ (eqToHom toOperation_leftSteps.{u}).post
    rw [(operation_eqToHom _).2, Category.id_comp]
    exact ((leftSteps.{u + 1}).map_id 2).trans (Category.id_comp _).symm

/-- Forgetting the first operator on the right regroups the last two steps. -/
theorem mk₁_dropFirst_rightSteps :
    ComposableArrows.mk₁ ((SubOperation.toOperation rightSteps.{u + 1}).map
        (dropFirst (π := toFinPtd) (σ := rightSteps) (0 : Fin 1) (le_refl (1 : Fin 3)))) =
      ComposableArrows.mk₁ (regroup.{u} joinLast surjective_joinLast) := by
  refine ComposableArrows.ext₁ toOperation_rightSteps rfl (Operation.Hom.ext ?_ ?_)
  · change _ = (eqToHom toOperation_rightSteps.{u}).pre ≫
      stepsMap joinLast surjective_joinLast ≫ 𝟙 _
    rw [(operation_eqToHom _).1, Category.comp_id]
    exact (Category.id_comp _).symm
  · change _ = (𝟙 _ ≫ 𝟙 _) ≫ (eqToHom toOperation_rightSteps.{u}).post
    rw [(operation_eqToHom _).2, Category.id_comp]
    exact ((rightSteps.{u + 1}).map_id 2).trans (Category.id_comp _).symm

/-- Forgetting the operators before the output, on the left. -/
theorem mk₁_toLast_leftSteps :
    ComposableArrows.mk₁ ((SubOperation.toOperation leftSteps.{u + 1}).map
        (toLast (π := toFinPtd) (σ := leftSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3)))) =
      ComposableArrows.mk₁ (Hecke.toOutputPart (Translations.stepsOperation.{u} 1)) :=
  rfl

/-- Forgetting the operators before the output, on the right. -/
theorem mk₁_toLast_rightSteps :
    ComposableArrows.mk₁ ((SubOperation.toOperation rightSteps.{u + 1}).map
        (toLast (π := toFinPtd) (σ := rightSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3)))) =
      ComposableArrows.mk₁ (Hecke.toOutputPart (Translations.stepsOperation.{u} 1)) :=
  rfl

end LanglandsTheory.UnitAssociative

end
