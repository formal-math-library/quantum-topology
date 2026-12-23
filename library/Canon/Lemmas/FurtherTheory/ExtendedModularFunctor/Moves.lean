/-
The moves of genus zero determine the data of the category.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.HalfTurn.Action

/-!
# The moves of genus zero determine the twist and the braiding

On the sphere with three holes, with a suitable label on the first, the twist of the second hole and
the half twist of the last two detect the twist and the braiding of the category.

## Main results

* `FurtherTheory.ExtendedModularFunctor.twist_eq_of_hasRibbonData`: the twist is determined.
* `FurtherTheory.ExtendedModularFunctor.symmetric_of_hasRibbonData_reverse`: the braiding is told
  from its inverse.
-/

universe v u

open CategoryTheory MonoidalCategory
open BordismB BordismB.ParametrizedSurface
open FurtherTheory.SMoveTorus

noncomputable section

namespace FurtherTheory.ExtendedModularFunctor

section Pairing

variable {D : Type u} [Category.{v} D]

/-- Identifications on both sides of two morphisms cancel. -/
theorem comp_eq_of_eqToHom {x a b c d : D} (p : a = b) (q : b = a) (r : c = d) {w : x ⟶ a}
    {s t : a ⟶ c} (h : (w ≫ eqToHom p) ≫ eqToHom q ≫ s ≫ eqToHom r =
      (w ≫ eqToHom p) ≫ eqToHom q ≫ t ≫ eqToHom r) : w ≫ s = w ≫ t := by
  subst p r
  simpa using h

variable [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]

/-- The coevaluation of `X` with its letters exchanged by the braiding. -/
def braidedCoevaluation (X : D) : 𝟙_ D ⟶ (Xᘁ : D) ⊗ X :=
  η_ X Xᘁ ≫ (β_ X Xᘁ).hom

/-- It detects morphisms out of `X`. -/
theorem eq_of_braidedCoevaluation {X Y : D} {f g : X ⟶ Y}
    (h : braidedCoevaluation X ≫ (Xᘁ : D) ◁ f = braidedCoevaluation X ≫ (Xᘁ : D) ◁ g) : f = g := by
  have key (f : X ⟶ Y) : f = (λ_ X).inv ≫ (η_ X Xᘁ ≫ f ▷ Xᘁ) ▷ X ≫ (α_ Y Xᘁ X).hom ≫
      Y ◁ ε_ X Xᘁ ≫ (ρ_ Y).hom := by
    have e := ExactPairing.evaluation_coevaluation X Xᘁ
    rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      reassoc_of% e]
    simp
  have e (f : X ⟶ Y) : braidedCoevaluation X ≫ (Xᘁ : D) ◁ f =
      (η_ X Xᘁ ≫ f ▷ Xᘁ) ≫ (β_ Y Xᘁ).hom := by
    simp [braidedCoevaluation]
  rw [e, e, cancel_mono] at h
  rw [key f, key g, h]

end Pairing

open TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ θ' : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (SimpleClass C)} (τ : TensorCat.ExtendedModularFunctor C θ hθ hC)

/-- **The moves of genus zero determine the twist.** -/
theorem twist_eq_of_hasRibbonData
    (H : HasRibbonData θ' τ.space τ.map τ.unionIso τ.glueIso τ.sphereIso) : θ' = θ := by
  refine Iso.ext (NatTrans.ext (funext fun X => ?_))
  let Z : C := (X ⊗ (𝟙_ C ⊗ 𝟙_ C))ᘁ
  let l : Fin 3 → C := ![Z, X, 𝟙_ C]
  have hs : (List.ofFn fun k => l (threeHoledStandard.order k)) = [Z] ++ X :: [𝟙_ C] := rfl
  let w : 𝟙_ C ⟶ tensorWord ([Z] ++ X :: [𝟙_ C]) := braidedCoevaluation (X ⊗ (𝟙_ C ⊗ 𝟙_ C))
  let x := (τ.sphereIso threeHoledStandard l).symm (w ≫ eqToHom (congrArg tensorWord hs.symm))
  have e := (H.twist threeHoledStandard [Z] X [𝟙_ C] turnMorphism holeTurn
    ⟨isDiscHomeo_holeTurn, rfl⟩ rfl isTurnAt_holeTurn l hs hs.symm x).symm.trans
    (τ.ribbonData.twist threeHoledStandard [Z] X [𝟙_ C] turnMorphism holeTurn
      ⟨isDiscHomeo_holeTurn, rfl⟩ rfl isTurnAt_holeTurn l hs hs.symm x)
  erw [LinearEquiv.apply_symm_apply] at e
  have e' : θ'.hom.app X ▷ (𝟙_ C ⊗ 𝟙_ C) = θ.hom.app X ▷ (𝟙_ C ⊗ 𝟙_ C) :=
    eq_of_braidedCoevaluation (comp_eq_of_eqToHom _ _ _ e)
  have key (f : X ⟶ X) : f = (ρ_ X).inv ≫ X ◁ (λ_ (𝟙_ C)).inv ≫ f ▷ (𝟙_ C ⊗ 𝟙_ C) ≫
      X ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ X).hom := by
    rw [← whisker_exchange_assoc]
    simp
  exact (key _).trans ((by rw [e'] : _ = _).trans (key _).symm)

/-- **The moves of genus zero tell the braiding from its inverse**: they are given by the reversed
braiding only if the braiding is symmetric. -/
theorem symmetric_of_hasRibbonData_reverse
    (H : @HasRibbonData C _ _ _ _ (reverseBraiding C) _ θ' τ.space τ.map τ.unionIso τ.glueIso
      τ.sphereIso) (V W : C) : (β_ V W).hom ≫ (β_ W V).hom = 𝟙 _ := by
  let Z : C := (V ⊗ (W ⊗ 𝟙_ C))ᘁ
  let l : Fin 3 → C := ![Z, W, V]
  have hs : (List.ofFn fun k => l (twistMorphism.perm (threeHoledStandard.order k))) =
      [Z] ++ V :: W :: [] := by
    change (List.ofFn fun k => (![Z, W, V] : Fin 3 → C) (_root_.Equiv.swap (1 : Fin 3) 2 k)) = _
    rfl
  have ht : [Z] ++ W :: V :: [] = List.ofFn fun k => l (threeHoledStandard.order k) := rfl
  let w : 𝟙_ C ⟶ tensorWord ([Z] ++ V :: W :: []) := braidedCoevaluation (V ⊗ (W ⊗ 𝟙_ C))
  let x := (τ.sphereIso threeHoledStandard fun k => l (twistMorphism.perm k)).symm
    (w ≫ eqToHom (congrArg tensorWord hs.symm))
  have e := (@HasRibbonData.braiding _ _ _ _ _ (reverseBraiding C) _ _ _ _ _ _ _ H _ _ _
    threeHoledStandard threeHoledStandard [Z] V W [] twistMorphism holeTwist
    ⟨isDiscHomeo_holeTwist, rfl⟩ rfl isHalfTwistAt_holeTwist l hs ht x).symm.trans
    (τ.ribbonData.braiding threeHoledStandard threeHoledStandard [Z] V W [] twistMorphism
      holeTwist ⟨isDiscHomeo_holeTwist, rfl⟩ rfl isHalfTwistAt_holeTwist l hs ht x)
  erw [LinearEquiv.apply_symm_apply] at e
  have e' : (α_ V W (𝟙_ C)).inv ≫ (β_ W V).inv ▷ 𝟙_ C ≫ (α_ W V (𝟙_ C)).hom =
      (α_ V W (𝟙_ C)).inv ≫ (β_ V W).hom ▷ 𝟙_ C ≫ (α_ W V (𝟙_ C)).hom :=
    eq_of_braidedCoevaluation (comp_eq_of_eqToHom _ _ _ e)
  rw [cancel_epi, cancel_mono] at e'
  have e'' : (β_ W V).inv = (β_ V W).hom := (cancel_epi (ρ_ (V ⊗ W)).hom).1 (by simpa using e')
  rw [← e'', Iso.inv_hom_id]

end FurtherTheory.ExtendedModularFunctor
