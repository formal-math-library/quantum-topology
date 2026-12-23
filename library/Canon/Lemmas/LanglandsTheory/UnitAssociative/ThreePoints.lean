import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.LanglandsTheory.Translations.StepOperation
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Bracketings
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepOperations

/-!
# Points of the two bracketings of three steps

Over a left fibration of spaces over operations and algebras a point of the operation of three
steps at once restricts, over a constant algebra, to the output and, in each bracketing, to the
second operator, with triangles over the maps of parts.

## Main results

* `LanglandsTheory.exists_restrictionTriangle`: the point and triangle of one bracketing;
* `LanglandsTheory.UnitAssociative.exists_threePoints`: those of both bracketings of three steps;
* `LanglandsTheory.UnitAssociative.toOperation_leftSteps`: their common operation.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsStatement

namespace LanglandsTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k}

/-- **A point restricts to the second operator** with a triangle to its restriction to the
output. -/
theorem exists_restrictionTriangle (hW : SSet.leftFibrations (lift ω β))
    {σ : ComposableArrows O 2} {r : Fin (π.obj (σ.obj 2)).card} (a y : W _⦋0⦌)
    (ρy : SSet.Edge a y)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r)))
    (hρy : ω.app _ ρy.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation σ).map (toLast r (Fin.zero_le (2 : Fin 3)))))
    (hρyβ : β.app _ ρy.edge = (DGAlgebra k).σ 0 (β.app _ a)) :
    ∃ (b : W _⦋0⦌) (ρ : SSet.Edge a b) (t : W _⦋2⦌),
      ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
        (partAtLevel π σ (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) r)) ∧
      ω.app _ ρ.edge = ComposableArrows.mk₁
        ((SubOperation.toOperation σ).map (dropFirst r (le_refl (1 : Fin 3)))) ∧
      β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a) ∧
      ω.app _ t = ComposableArrows.mk₂
        ((SubOperation.toOperation σ).map (dropFirst r (Fin.le_last (1 : Fin 3))))
        ((SubOperation.toOperation σ).map (toLast r (Fin.le_last (1 : Fin 3)))) ∧
      W.δ 2 t = ρ.edge ∧ W.δ 1 t = ρy.edge ∧
      β.app _ t = (DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 (β.app _ a)) := by
  obtain ⟨b, ρ, hb, hρ, hρβ⟩ := exists_restriction hW (dropFirst r (le_refl (1 : Fin 3))) a ha
  obtain ⟨t, ht₂, ht₁, ht⟩ := hW.exists_triangle ρ.edge ρy.edge
    ((ComposableArrows.mk₂
      ((SubOperation.toOperation σ).map (dropFirst r (Fin.le_last (1 : Fin 3))))
      ((SubOperation.toOperation σ).map (toLast r (Fin.le_last (1 : Fin 3)))),
      (DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 (β.app _ a))) :
      (nerve (Operation π) ⊗ DGAlgebra k) _⦋2⦌)
    (ρ.src_eq.trans ρy.src_eq.symm)
    (Prod.ext ((nerve.δ₂_mk₂_eq _ _).trans hρ.symm)
      ((SSet.δ_comp_σ_succ_apply 1 _).trans hρβ.symm))
    (Prod.ext ((nerve.δ₁_mk₂_eq _ _).trans ((congrArg ComposableArrows.mk₁
        (((SubOperation.toOperation σ).map_comp _ _).symm.trans (congrArg _
          (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)))).trans hρy.symm))
      ((SSet.δ_comp_σ_self_apply 1 _).trans hρyβ.symm))
  exact ⟨b, ρ, t, hb, hρ, hρβ, congrArg Prod.fst ht, ht₂, ht₁, congrArg Prod.snd ht⟩

namespace UnitAssociative

open FactorisationOperad

/-- The composite of a bracketing of three steps has the operation of three steps at once. -/
theorem toOperation_leftSteps :
    (SubOperation.toOperation leftSteps.{u + 1}).obj (partAtLevel toFinPtd leftSteps.{u + 1}
      (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1)) =
        Translations.stepsOperation.{u} 2 :=
  (toOperation_obj_eq whiskerLeft_bracketings.1
    (x := partAtLevel toFinPtd (ComposableArrows.mk₁ (stepsMap (all 3) (surjective_all 2)))
      (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) (0 : Fin 1))
    rfl rfl rfl HEq.rfl).trans rfl

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {β : W ⟶ DGAlgebra k}

/-- **The points of both bracketings of three steps** at a point over their composite. -/
theorem exists_threePoints (hW : SSet.leftFibrations (lift ω β)) (a : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps.{u + 1}).obj
      (partAtLevel toFinPtd leftSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _)
        (0 : Fin 1)))) :
    ∃ (y : W _⦋0⦌) (ρy : SSet.Edge a y),
      ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps.{u + 1}).obj
        (partAtLevel toFinPtd leftSteps (i := 2) (l := 2) (j := 2) le_rfl le_rfl (0 : Fin 1))) ∧
      ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation rightSteps.{u + 1}).obj
        (partAtLevel toFinPtd rightSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _)
          (0 : Fin 1))) ∧
      ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation rightSteps.{u + 1}).obj
        (partAtLevel toFinPtd rightSteps (i := 2) (l := 2) (j := 2) le_rfl le_rfl (0 : Fin 1))) ∧
      β.app _ ρy.edge = (DGAlgebra k).σ 0 (β.app _ a) ∧
      (∃ (b : W _⦋0⦌) (ρ : SSet.Edge a b) (t : W _⦋2⦌),
        ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps.{u + 1}).obj
          (partAtLevel toFinPtd leftSteps (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _)
            (0 : Fin 1))) ∧
        ω.app _ ρ.edge = ComposableArrows.mk₁ ((SubOperation.toOperation leftSteps.{u + 1}).map
          (dropFirst (π := toFinPtd) (σ := leftSteps) (0 : Fin 1) (le_refl (1 : Fin 3)))) ∧
        β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a) ∧
        ω.app _ t = ComposableArrows.mk₂
          ((SubOperation.toOperation leftSteps.{u + 1}).map
            (dropFirst (π := toFinPtd) (σ := leftSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3))))
          ((SubOperation.toOperation leftSteps.{u + 1}).map
            (toLast (π := toFinPtd) (σ := leftSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3)))) ∧
        W.δ 2 t = ρ.edge ∧ W.δ 1 t = ρy.edge ∧
        β.app _ t = (DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 (β.app _ a))) ∧
      ∃ (b : W _⦋0⦌) (ρ : SSet.Edge a b) (t : W _⦋2⦌),
        ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation rightSteps.{u + 1}).obj
          (partAtLevel toFinPtd rightSteps (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _)
            (0 : Fin 1))) ∧
        ω.app _ ρ.edge = ComposableArrows.mk₁ ((SubOperation.toOperation rightSteps.{u + 1}).map
          (dropFirst (π := toFinPtd) (σ := rightSteps) (0 : Fin 1) (le_refl (1 : Fin 3)))) ∧
        β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a) ∧
        ω.app _ t = ComposableArrows.mk₂
          ((SubOperation.toOperation rightSteps.{u + 1}).map
            (dropFirst (π := toFinPtd) (σ := rightSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3))))
          ((SubOperation.toOperation rightSteps.{u + 1}).map
            (toLast (π := toFinPtd) (σ := rightSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3)))) ∧
        W.δ 2 t = ρ.edge ∧ W.δ 1 t = ρy.edge ∧
        β.app _ t = (DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 (β.app _ a)) := by
  obtain ⟨y, ρy, hy, hρy, hρyβ⟩ := exists_restriction hW
    (toLast (π := toFinPtd) (σ := leftSteps.{u + 1}) (0 : Fin 1) (Fin.zero_le (2 : Fin 3))) a ha
  have hl := whiskerLeft_bracketings.{u + 1}.1
  have hr := whiskerLeft_bracketings.{u + 1}.2
  let τ : ComposableArrows FactorisationOperad.{u + 1} 1 :=
    ComposableArrows.mk₁ (stepsMap (all 3) (surjective_all 2))
  let xa := partAtLevel toFinPtd τ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) (0 : Fin 1)
  let xc := partAtLevel toFinPtd τ (i := 0) (l := 1) (j := 1) (Fin.zero_le _) le_rfl (0 : Fin 1)
  let xy := partAtLevel toFinPtd τ (i := 1) (l := 1) (j := 1) le_rfl le_rfl (0 : Fin 1)
  let fy : xc ⟶ xy := ⟨Fin.zero_le _, le_rfl, le_rfl, by
    rw [show τ.map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 _ from τ.map_id _]
    exact congrFun (positionMap_id toFinPtd (τ.obj 1)) _⟩
  have ha' : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation rightSteps.{u + 1}).obj
      (partAtLevel toFinPtd rightSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _)
        (0 : Fin 1))) :=
    ha.trans (congrArg _ ((toOperation_obj_eq hl (x := xa) rfl rfl rfl HEq.rfl).trans
      (toOperation_obj_eq hr (x := xa) rfl rfl rfl HEq.rfl).symm))
  have hy' : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation rightSteps.{u + 1}).obj
      (partAtLevel toFinPtd rightSteps (i := 2) (l := 2) (j := 2) le_rfl le_rfl (0 : Fin 1))) :=
    hy.trans (congrArg _ ((toOperation_obj_eq hl (x := xy) rfl rfl rfl HEq.rfl).trans
      (toOperation_obj_eq hr (x := xy) rfl rfl rfl HEq.rfl).symm))
  have hρy' : ω.app _ ρy.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation rightSteps.{u + 1}).map
        (toLast (π := toFinPtd) (σ := rightSteps) (0 : Fin 1) (Fin.zero_le (2 : Fin 3)))) :=
    hρy.trans ((mk₁_toOperation_eq hl rfl rfl rfl HEq.rfl rfl rfl rfl HEq.rfl fy _).trans
      (mk₁_toOperation_eq hr rfl rfl rfl HEq.rfl rfl rfl rfl HEq.rfl fy _).symm)
  exact ⟨y, ρy, hy, ha', hy', hρyβ, exists_restrictionTriangle hW a y ρy ha hρy hρyβ,
    exists_restrictionTriangle hW a y ρy ha' hρy' hρyβ⟩

end UnitAssociative

end LanglandsTheory

end
