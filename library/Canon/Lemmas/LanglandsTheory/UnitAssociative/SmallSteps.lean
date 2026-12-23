import Canon.Lemmas.LanglandsTheory.UnitAssociative.SmallMoves
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepBracketings

/-!
# The last products of two bracketings are products of two steps

The moves at the restrictions to the second operators of the bracketings of three steps are moves
of the convolution of two steps: they are jointly injective in degree `q` at each leaf once those
two products are so in all pairs of degrees of total `3 q`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.whiskerLeft_second`,
  `LanglandsTheory.UnitAssociative.positionMap_eq_top`: the second operator and the positions;
* `LanglandsTheory.UnitAssociative.smallMovesJointlyInjective_of_pairSteps`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul LanglandsStatement FactorisationOperad

namespace LanglandsTheory.UnitAssociative

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation toFinPtd.{u + 1})}
  {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k}
  (F : nerve FactorisationOperad.{u + 1} ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)
  (f : Fin 3 →o Fin 2) (hf : Function.Surjective f)

/-- The second operator of a bracketing is the convolution of two steps. -/
theorem whiskerLeft_second :
    (ComposableArrows.mk₂ (stepsMap.{u + 1} f hf) (stepsMap (all 2) (surjective_all 1))).whiskerLeft
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor = pairSteps :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- All positions of a bracketing go to the output. -/
theorem positionMap_eq_top (s : Fin 3) (c : Fin (toFinPtd.{u + 1}.obj
    ((ComposableArrows.mk₂ (stepsMap f hf) (stepsMap (all 2) (surjective_all 1))).obj s)).card) :
    positionMap toFinPtd ((ComposableArrows.mk₂ (stepsMap f hf)
      (stepsMap (all 2) (surjective_all 1))).map (homOfLE (Fin.le_last s))) c =
        some (0 : Fin 1) := by
  fin_cases s
  · rfl
  · rfl
  · change positionMap _ (𝟙 _) _ = _
    rw [positionMap_id]
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- **The small moves of the bracketings of three steps are jointly injective in degree `q`** once
the products of two steps at the restricted points are, over the common output, in all pairs of
degrees of total `3 q`. -/
theorem smallMovesJointlyInjective_of_pairSteps (a y b b' : W _⦋0⦌) (ha₀ hy ha₀' hy' hb hb')
    (ρ : SSet.Edge a b) (ρ' : SSet.Edge a b') (w w' : W _⦋1⦌) (q : ℤ)
    (H : RestrictedMovesJointlyInjective F hF pairSteps (0 : Fin 1) b b' y w w' (3 * q)) :
    SmallMovesJointlyInjective (σ := leftSteps) F hF (σ' := rightSteps) (0 : Fin 1) (0 : Fin 1)
      a y ha₀ hy ha₀' hy' b hb ρ w b' hb' ρ' w' q := by
  refine smallMovesJointlyInjective_of_restricted (σ := leftSteps) (σ' := rightSteps)
    (τ := pairSteps) (θ := (SimplexCategory.δ (0 : Fin 3)).toOrderHom) (r₀ := (0 : Fin 1))
    F hF (positionMap_eq_top joinFirst surjective_joinFirst)
    (positionMap_eq_top joinLast surjective_joinLast) rfl rfl rfl
    (whiskerLeft_second joinFirst surjective_joinFirst)
    (whiskerLeft_second joinLast surjective_joinLast) HEq.rfl HEq.rfl a y b b' ha₀ hy ha₀' hy' hb
    hb' ρ ρ' w w' q ?_
  exact H

end LanglandsTheory.UnitAssociative

end
