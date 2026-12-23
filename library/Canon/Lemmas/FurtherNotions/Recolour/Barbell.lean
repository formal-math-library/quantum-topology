import Canon.Lemmas.DGGPR.Bichrome.Barbell
import Canon.Lemmas.FurtherNotions.Recolour.Composition

/-!
# Recolouring the barbell

The barbell has coupons with legs: below the lowest one are the two ends of an arc, the first
directed downwards there and the second upwards, and so above the highest one in the other order.
If the colours of these coupons are composites with an evaluation and a coevaluation, then a
monoidal functor carries them to the composites with the evaluation and the coevaluation of the
image.

## Main results

* `FurtherNotions.Recolour.mapDiagram_barbell`: the recoloured barbell.
-/

open CategoryTheory MonoidalCategory RibbonGraphB StandardForms.SkeinBaseChange DGGPR
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u v' u'

namespace FurtherNotions.Recolour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RightRigidCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- The comparison of duals carries the image of the coevaluation to the coevaluation of the
image. -/
theorem coevaluation_whiskerLeft_dualComparison (X : C) :
    F.map (η_ X Xᘁ) ≫ δ F X Xᘁ ≫ F.obj X ◁ (dualComparison F X).hom =
      η F ≫ η_ (F.obj X) (F.obj X)ᘁ := by
  have h := @coevaluation_comp_rightAdjointMate D _ _ (F.obj X) (F.obj X) ⟨(F.obj X)ᘁ⟩
    (@HasRightDual.mk D _ _ (F.obj X) (F.obj Xᘁ) (Functor.Monoidal.mapExactPairing F X Xᘁ)) (𝟙 _)
  rw [id_whiskerRight, Category.comp_id] at h
  rw [← h]
  change _ = η F ≫ (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ) ≫ F.obj X ◁ (dualComparison F X).hom
  simp

theorem colouring_ext {Γ : RibbonGraphB} {K K' : Γ.Colouring D} (hr : K.ribbon = K'.ribbon)
    (hc : ∀ c, K.coupon c ≍ K'.coupon c) : K = K' := by
  obtain ⟨r, k⟩ := K
  obtain ⟨r', k'⟩ := K'
  obtain rfl : r = r' := hr
  exact congrArg (Colouring.mk r) (funext fun c => eq_of_heq (hc c))

theorem mapColouring_barbell {R Z Z' R' : C} (a : 𝟙_ C ⟶ Z) (g : Z ⟶ Z') (b : Z' ⟶ 𝟙_ C) :
    mapColouring F (barbellColouring (ε_ R Rᘁ ≫ a) g (b ≫ η_ R' R'ᘁ)) =
      barbellColouring (ε_ (F.obj R) (F.obj R)ᘁ ≫ ε F ≫ F.map a) (F.map g)
        (F.map b ≫ η F ≫ η_ (F.obj R') (F.obj R')ᘁ) := by
  let col : Fin 4 → C := ![R, Z, Z', R']
  have up : ∀ (r : Fin 4) (e : Bool), (legComparison F barbellGraph col e (r, e)).hom ≍
      𝟙 (F.obj (col r)) := fun r e => by
    unfold legComparison
    rw [dif_pos (by cases e <;> rfl)]
    cases e <;> exact HEq.rfl
  have down : ∀ (r : Fin 4) (e : Bool), (legComparison F barbellGraph col e (r, !e)).hom ≍
      (dualComparison F (col r)).hom := fun r e => by
    unfold legComparison
    rw [dif_neg (by cases e <;> simp [upward])]
    cases e <;> exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))
  refine colouring_ext (funext fun r => by fin_cases r <;> rfl) fun c => ?_
  fin_cases c
  · have e0 : legComparison F barbellGraph col true ((0 : Fin 4), false) = dualComparison F R :=
      Iso.ext (eq_of_heq (down 0 true))
    have e1 : legComparison F barbellGraph col true ((0 : Fin 4), true) = Iso.refl (F.obj R) :=
      Iso.ext (eq_of_heq (up 0 true))
    have e2 : legComparison F barbellGraph col false ((1 : Fin 4), false) = Iso.refl (F.obj Z) :=
      Iso.ext (eq_of_heq (up 1 false))
    refine heq_of_eq ((congrArg₂ (fun (t : F.obj Rᘁ ⊗ F.obj R ≅ (F.obj R)ᘁ ⊗ F.obj R)
      (u : F.obj Z ≅ F.obj Z) => (t.inv ≫ μ F Rᘁ R) ≫ F.map (ε_ R Rᘁ ≫ a) ≫ u.hom)
      (congrArg₂ (fun i j => i ⊗ᵢ j) e0 e1) e2).trans ?_)
    have h : (dualComparison F R).inv ▷ F.obj R ≫ μ F Rᘁ R ≫ F.map (ε_ R Rᘁ) =
        ε_ (F.obj R) (F.obj R)ᘁ ≫ ε F := by
      simpa using (congrArg (fun t => (dualComparison F R).inv ▷ F.obj R ≫ t ≫ ε F)
        (dualComparison_whiskerRight_evaluation F R)).symm
    simp only [tensorIso_inv, Iso.refl_inv, Iso.refl_hom, Category.comp_id, tensorHom_id,
      Category.assoc, F.map_comp]
    rw [reassoc_of% h]
    rfl
  · have e1 : legComparison F barbellGraph col true ((1 : Fin 4), true) = Iso.refl (F.obj Z) :=
      Iso.ext (eq_of_heq (up 1 true))
    have e2 : legComparison F barbellGraph col false ((2 : Fin 4), false) = Iso.refl (F.obj Z') :=
      Iso.ext (eq_of_heq (up 2 false))
    refine heq_of_eq ((congrArg₂ (fun (t : F.obj Z ≅ F.obj Z) (u : F.obj Z' ≅ F.obj Z') =>
      t.inv ≫ F.map g ≫ u.hom) e1 e2).trans ?_)
    simp only [Iso.refl_inv, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  · have e0 : legComparison F barbellGraph col true ((2 : Fin 4), true) = Iso.refl (F.obj Z') :=
      Iso.ext (eq_of_heq (up 2 true))
    have e1 : legComparison F barbellGraph col false ((3 : Fin 4), false) = Iso.refl (F.obj R') :=
      Iso.ext (eq_of_heq (up 3 false))
    have e2 : legComparison F barbellGraph col false ((3 : Fin 4), true) = dualComparison F R' :=
      Iso.ext (eq_of_heq (down 3 false))
    refine heq_of_eq ((congrArg₂ (fun (u : F.obj Z' ≅ F.obj Z')
      (t : F.obj R' ⊗ F.obj R'ᘁ ≅ F.obj R' ⊗ (F.obj R')ᘁ) =>
      u.inv ≫ F.map (b ≫ η_ R' R'ᘁ) ≫ δ F R' R'ᘁ ≫ t.hom) e0
      (congrArg₂ (fun i j => i ⊗ᵢ j) e1 e2)).trans ?_)
    simp only [tensorIso_hom, Iso.refl_inv, Iso.refl_hom, Category.id_comp, id_tensorHom,
      Category.assoc, F.map_comp]
    rw [coevaluation_whiskerLeft_dualComparison]
    rfl

/-- **Coupons with legs**: the barbell recoloured by a monoidal functor. -/
theorem mapDiagram_barbell {R Z Z' R' : C} (a : 𝟙_ C ⟶ Z) (g : Z ⟶ Z') (b : Z' ⟶ 𝟙_ C) :
    mapDiagram F (barbell (ε_ R Rᘁ ≫ a) g (b ≫ η_ R' R'ᘁ)) =
      barbell (ε_ (F.obj R) (F.obj R)ᘁ ≫ ε F ≫ F.map a) (F.map g)
        (F.map b ≫ η F ≫ η_ (F.obj R') (F.obj R')ᘁ) := by
  have h : mapColouring F (barbell (ε_ R Rᘁ ≫ a) g (b ≫ η_ R' R'ᘁ)).colouring = _ :=
    mapColouring_barbell F a g b
  unfold mapDiagram
  simp only [h]
  rfl

end FurtherNotions.Recolour
