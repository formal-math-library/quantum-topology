/-
Local modules as bimodules with crossings of the datum of a commutative algebra.
-/
import Canon.DefectTQFT.Orbifold.CrossingCategory
import Canon.Lemmas.FurtherNotions.CommutativeDatum.LocalCoaction

/-!
# Local modules as bimodules with crossings

A local module over a commutative algebra `A` crosses the lines of the orbifold datum of `A` by
acting and coacting.

## Main definitions

* `FurtherNotions.CommutativeDatum.crossing M`, `crossingBar M`: the crossing and the crossing back.
* `FurtherNotions.CommutativeDatum.localObject M`: the bimodule with crossings.
-/

universe w v u

noncomputable section

namespace FurtherNotions.CommutativeDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C}
  [FrobeniusObj A]

section Crossing

variable (M : LocalMod A)

/-- The crossing of a local module past the algebra: the action and the coaction. -/
def crossing : M.X ⊗ A ⟶ A ⊗ M.X :=
  M.act ≫ coactLeft M

/-- The crossing of a local module back past the algebra. -/
def crossingBar : A ⊗ M.X ⟶ M.X ⊗ A :=
  leftAct M ≫ coactRight M

variable [IsCommMonObj A]

/-- A local module as a bimodule. -/
def localBimodule : BimoduleStructure A A M.X where
  actLeft := leftAct M
  actRight := M.act
  one_actLeft := one_leftAct M
  mul_actLeft := mul_leftAct M
  actRight_one := M.act_one
  actRight_mul := M.act_mul
  actLeft_actRight := leftAct_act M

/-- The crossing is linear for the left actions. -/
theorem actFirstLeft_crossing : actFirstLeft (leftAct M) A ≫ crossing M =
    A ◁ crossing M ≫ actFirstLeft μ[A] M.X := by
  simp only [actFirstLeft, crossing, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← leftAct_coactLeft, ← Category.assoc (leftAct M ▷ A), leftAct_act]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The crossing is linear for the right actions of the sheet that is crossed. -/
theorem actSecondRight_crossing : actSecondRight μ[A] M.X ≫ crossing M =
    crossing M ▷ A ≫ actSecondRight M.act A := by
  simp only [actSecondRight, crossing, Category.assoc, comp_whiskerRight]
  rw [← act_coactLeft, reassoc_of% M.act_mul]
  simp only [Iso.hom_inv_id_assoc]

/-- The crossing is linear for the right action of the other sheet. -/
theorem actSecondRight_crossing_other (ov : Bool) : actSecondRight μ[A] M.X ≫ crossing M =
    crossing M ▷ A ≫ actFirstRight ov μ[A] M.X := by
  simp only [actSecondRight, actFirstRight, crossing, Category.assoc, comp_whiskerRight]
  rw [← act_coactLeft_first, reassoc_of% M.act_mul]
  simp only [Iso.hom_inv_id_assoc]

/-- The crossing back is linear for the left actions. -/
theorem actFirstLeft_crossingBar : actFirstLeft μ[A] M.X ≫ crossingBar M =
    A ◁ crossingBar M ≫ actFirstLeft (leftAct M) A := by
  simp only [actFirstLeft, crossingBar, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← leftAct_coactRight, ← Category.assoc (μ[A] ▷ M.X), mul_leftAct]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The crossing back is linear for the right actions of the sheet that is crossed. -/
theorem actSecondRight_crossingBar : actSecondRight M.act A ≫ crossingBar M =
    crossingBar M ▷ A ≫ actSecondRight μ[A] M.X := by
  simp only [actSecondRight, crossingBar, Category.assoc, comp_whiskerRight]
  rw [← act_coactRight, ← Category.assoc (leftAct M ▷ A), leftAct_act]
  simp only [Category.assoc]

/-- The crossing back is linear for the right action of the other sheet. -/
theorem actFirstRight_crossingBar (ov : Bool) : actFirstRight ov μ[A] M.X ≫ crossingBar M =
    crossingBar M ▷ A ≫ actSecondRight μ[A] M.X := by
  rw [← actSecondRight_crossingBar, actFirstRight, actSecondRight, crossingBar]
  simp only [Category.assoc]
  rw [← Category.assoc (μ[A] ▷ M.X), mul_leftAct]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    crossLeftwards_leftAct]

variable (hA : Δ[A] ≫ μ[A] = 𝟙 A)
include hA

/-- The left coaction is a section of the left action. -/
@[reassoc]
theorem coactLeft_leftAct : coactLeft M ≫ leftAct M = 𝟙 M.X :=
  coLeft_act hA (one_leftAct M) (mul_leftAct M)

omit [IsCommMonObj A] in
/-- The right coaction is a section of the right action. -/
@[reassoc]
theorem coactRight_act : coactRight M ≫ M.act = 𝟙 M.X :=
  coRight_act hA M.act_one M.act_mul

omit [IsCommMonObj A] in
/-- The crossing absorbs the contraction below. -/
theorem contraction_crossing : contraction M.act μ[A] ≫ crossing M = crossing M := by
  rw [← act_coRight M.act_mul, crossing, Category.assoc]
  exact congrArg (M.act ≫ ·) (coactRight_act_assoc M hA _)

/-- The crossing absorbs the contraction above. -/
theorem crossing_contraction : crossing M ≫ contraction μ[A] (leftAct M) = crossing M := by
  rw [← act_coLeft (mul_leftAct M), crossing, Category.assoc, coactLeft_leftAct_assoc M hA]
  rfl

/-- The crossing back absorbs the contraction above. -/
theorem contraction_crossingBar : contraction μ[A] (leftAct M) ≫ crossingBar M = crossingBar M := by
  rw [← act_coLeft (mul_leftAct M), crossingBar, Category.assoc]
  exact congrArg (leftAct M ≫ ·) (coactLeft_leftAct_assoc M hA _)

omit [IsCommMonObj A] in
/-- The crossing back absorbs the contraction below. -/
theorem crossingBar_contraction : crossingBar M ≫ contraction M.act μ[A] = crossingBar M := by
  rw [← act_coRight M.act_mul, crossingBar, Category.assoc, coactRight_act_assoc M hA]
  rfl

/-- The crossing and the crossing back are inverse below. -/
theorem crossing_crossingBar : crossing M ≫ crossingBar M = contraction M.act μ[A] := by
  rw [← act_coRight M.act_mul, crossing, crossingBar, Category.assoc,
    coactLeft_leftAct_assoc M hA]
  rfl

/-- The crossing and the crossing back are inverse above. -/
theorem crossingBar_crossing : crossingBar M ≫ crossing M = contraction μ[A] (leftAct M) := by
  rw [← act_coLeft (mul_leftAct M), crossing, crossingBar, Category.assoc,
    coactRight_act_assoc M hA]
  rfl

/-- Two crossings one after the other above a point. -/
theorem point_crossing_crossing : M.X ◁ (μ[A] ≫ Δ[A]) ≫ (α_ M.X A A).inv ≫ crossing M ▷ A ≫
      (α_ A M.X A).hom ≫ A ◁ crossing M =
    M.X ◁ μ[A] ≫ M.act ≫ coactLeft M ≫ A ◁ coactLeft M := by
  have h : M.X ◁ Δ[A] ≫ M.X ◁ μ[A] = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, hA, MonoidalCategory.whiskerLeft_id]
  simp only [crossing, comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← act_coactLeft_assoc, ← reassoc_of% M.act_mul, reassoc_of% h]

/-- The crossing slides past a point, over the line beside it. -/
theorem crossing_slide_fst : (α_ M.X A A).inv ≫ crossing M ▷ A ≫ (α_ A M.X A).hom ≫
      A ◁ (β_ A M.X).inv ≫ (α_ A A M.X).inv ≫ (μ[A] ≫ Δ[A]) ▷ M.X ≫ (α_ A A M.X).hom =
    M.X ◁ (μ[A] ≫ Δ[A]) ≫ (α_ M.X A A).inv ≫ (crossing M ⊗ₘ 𝟙 A) ≫ (α_ A M.X A).hom ≫
      A ◁ crossing M := by
  rw [tensorHom_id, point_crossing_crossing M hA]
  simp only [crossing, comp_whiskerRight, Category.assoc]
  have h := act_coactLeft_first_assoc M true (Δ[A] ▷ M.X ≫ (α_ A A M.X).hom)
  simp only [crossLeftwards, Iso.symm_hom] at h
  rw [← h, coactLeft_coactLeft, ← reassoc_of% M.act_mul]

/-- The crossing slides past a point, both lines below it. -/
theorem crossing_slide_snd : (α_ M.X A A).inv ≫ (crossing M ≫ 𝟙 A ▷ M.X) ▷ A ≫
      (α_ A M.X A).hom ≫ A ◁ crossing M ≫ (α_ A A M.X).inv ≫ (μ[A] ≫ Δ[A]) ▷ M.X ≫
        (α_ A A M.X).hom =
    M.X ◁ (μ[A] ≫ Δ[A]) ≫ (α_ M.X A A).inv ≫ (crossing M ⊗ₘ 𝟙 A) ≫ (α_ A M.X A).hom ≫
      A ◁ crossing M := by
  rw [tensorHom_id, point_crossing_crossing M hA, id_whiskerRight, Category.comp_id]
  simp only [crossing, comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← act_coactLeft_assoc, ← coactLeft_coactLeft_assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, hA, id_whiskerRight, Category.id_comp, coactLeft_coactLeft,
    ← reassoc_of% M.act_mul]

/-- The crossing slides past a point, under the line beside it. -/
theorem crossing_slide_third : (α_ M.X A A).inv ≫ (crossing M ≫ 𝟙 A ▷ M.X) ▷ A ≫
      (α_ A M.X A).hom ≫ A ◁ crossing M ≫ (α_ A A M.X).inv ≫ (μ[A] ≫ Δ[A]) ▷ M.X ≫
        (α_ A A M.X).hom =
    M.X ◁ (μ[A] ≫ Δ[A]) ≫ (α_ M.X A A).inv ≫ crossing M ▷ A ≫ (α_ A M.X A).hom ≫
      A ◁ (β_ M.X A).hom := by
  have h := coactRight_crossLeftwards M false
  simp only [crossLeftwards] at h
  rw [crossing_slide_snd M hA, tensorHom_id, point_crossing_crossing M hA]
  simp only [crossing, comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← act_coactRight_comul_assoc, coactRight_coactLeft_assoc,
    ← MonoidalCategory.whiskerLeft_comp, h]

end Crossing

section Datum

variable [RightRigidCategory C] [IsCommMonObj A] {θ : 𝟭 C ≅ 𝟭 C}
  {k : Type w} [Field k] [Preadditive C] [Linear k C]
  (hk : ∃ e : k ≃* End (𝟙_ C), ∀ c, e c = c • 1) (hθ : IsRibbon θ)
  (hs : IsSymmetricAlgebra A θ ε[A]) (hA : Δ[A] ≫ μ[A] = 𝟙 A)

/-- Both right actions on the surface label are the product. -/
theorem datum_actAt (i : Fin 2) : (datum A hk hθ hs hA).actAt i = μ[A] := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  exacts [actFactorFst_mul (A := A), actFactorSnd_mul (A := A)]

/-- The weight of the region left of the surface is trivial. -/
theorem datum_weightLeft : (datum A hk hθ hs hA).weightLeft = 𝟙 A := by
  have h : actLeftBy μ[A] (𝟙 A) = 𝟙 A := actLeftBy_id (MonObj.one_mul A)
  exact (congrArg₂ (· ≫ ·) h h).trans (Category.comp_id _)

/-- The weights of the regions right of the surface are trivial. -/
theorem datum_weightAt (i : Fin 2) : (datum A hk hθ hs hA).weightAt i = 𝟙 A := by
  have h : actRightBy μ[A] (𝟙 A) = 𝟙 A := actRightBy_id (MonObj.mul_one A)
  have h' : actRightBy ((datum A hk hθ hs hA).actAt i) (𝟙 A) = 𝟙 A :=
    (congrArg (fun a => actRightBy a (𝟙 A)) (datum_actAt hk hθ hs hA i)).trans h
  exact (congrArg₂ (· ≫ ·) h' h').trans (Category.comp_id _)

/-- The inverse weight of the region left of the surface is trivial. -/
theorem datum_weightLeftInv : (datum A hk hθ hs hA).weightLeftInv = 𝟙 A :=
  datum_weightLeft hk hθ hs hA

/-- The inverse weights of the regions right of the surface are trivial. -/
theorem datum_weightAtInv (i : Fin 2) : (datum A hk hθ hs hA).weightAtInv i = 𝟙 A :=
  datum_weightAt hk hθ hs hA i

/-- The crossing with the line bent is the crossing back. -/
theorem pairingMapRight_bendCrossing (M : LocalMod A) :
    pairingMapRight A ε[A] ▷ M.X ≫ (datum A hk hθ hs hA).bendCrossing (crossing M) =
      crossingBar M ≫ M.X ◁ pairingMapRight A ε[A] := by
  have he := pairingMapRight_evaluation (A := A)
  have hη := coevaluation_eq_copairing (A := A)
  change pairingMapRight A ε[A] ▷ M.X ≫ ((ρ_ _).inv ≫ ((Aᘁ : C) ⊗ M.X) ◁ η_ A (Aᘁ : C) ⊗≫
    (Aᘁ : C) ◁ crossing M ▷ (Aᘁ : C) ⊗≫ ε_ A (Aᘁ : C) ▷ (M.X ⊗ (Aᘁ : C)) ≫ (λ_ _).hom) = _
  generalize pairingMapRight A ε[A] = u at he hη ⊢
  have hK : (ρ_ M.X).inv ≫ M.X ◁ η_ A (Aᘁ : C) ≫ (α_ M.X A (Aᘁ : C)).inv ≫ M.act ▷ (Aᘁ : C) =
      coactRight M ≫ M.X ◁ u := by
    rw [hη, MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      whisker_exchange]
    simp only [coactRight, coRight, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ u ▷ M.X ⊗≫ (Aᘁ : C) ◁ (((ρ_ M.X).inv ≫ M.X ◁ η_ A (Aᘁ : C) ≫
          (α_ M.X A (Aᘁ : C)).inv ≫ M.act ▷ (Aᘁ : C)) ≫ coactLeft M ▷ (Aᘁ : C)) ⊗≫
            ε_ A (Aᘁ : C) ▷ (M.X ⊗ (Aᘁ : C)) ⊗≫ 𝟙 _ := by
      unfold crossing; monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ M.X ≫ (Aᘁ : C) ◁ (coactRight M ≫ coactLeft M ▷ A ≫ (α_ A M.X A).hom)) ⊗≫
          ((((Aᘁ : C) ⊗ A) ⊗ M.X) ◁ u ≫ ε_ A (Aᘁ : C) ▷ M.X ▷ (Aᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [hK, Category.assoc, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (coactRight M ≫ coactLeft M ▷ A ≫ (α_ A M.X A).hom) ⊗≫
          (u ▷ A ≫ ε_ A (Aᘁ : C)) ▷ (M.X ⊗ A) ⊗≫ M.X ◁ u := by
      rw [← whisker_exchange, whisker_exchange (ε_ A (Aᘁ : C) ▷ M.X)]; monoidal
    _ = A ◁ coactRight M ≫ (α_ A M.X A).inv ≫ (A ◁ coactLeft M ≫ (α_ A A M.X).inv ≫
          (μ[A] ≫ ε[A]) ▷ M.X ≫ (λ_ M.X).hom) ▷ A ≫ M.X ◁ u := by
      rw [he]; monoidal
    _ = _ := by
      rw [coactLeft_form, crossingBar, leftAct_coactRight]; simp only [Category.assoc]

/-- The crossing back with the line bent is the crossing. -/
theorem pairingMapRight_bendCrossingBar (M : LocalMod A) :
    M.X ◁ pairingMapRight A ε[A] ≫ (datum A hk hθ hs hA).bendCrossingBar (crossingBar M) =
      crossing M ≫ pairingMapRight A ε[A] ▷ M.X := by
  have he := pairingMapRight_evaluationTwisted hθ hs
  have hη := coevaluationTwisted_eq_copairing hs
  change M.X ◁ pairingMapRight A ε[A] ≫ ((λ_ _).inv ≫
    coevaluationTwisted θ A ▷ (M.X ⊗ (Aᘁ : C)) ⊗≫ (Aᘁ : C) ◁ crossingBar M ▷ (Aᘁ : C) ⊗≫
      ((Aᘁ : C) ⊗ M.X) ◁ evaluationTwisted θ A ≫ (ρ_ _).hom) = _
  generalize pairingMapRight A ε[A] = u at he hη ⊢
  have hK : (λ_ M.X).inv ≫ coevaluationTwisted θ A ▷ M.X ≫ (α_ (Aᘁ : C) A M.X).hom ≫
      (Aᘁ : C) ◁ leftAct M = coactLeft M ≫ u ▷ M.X := by
    rw [hη, comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange]
    simp only [coactLeft, coLeft, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ M.X ◁ u ⊗≫ (((λ_ M.X).inv ≫ coevaluationTwisted θ A ▷ M.X ≫
          (α_ (Aᘁ : C) A M.X).hom ≫ (Aᘁ : C) ◁ leftAct M) ≫ (Aᘁ : C) ◁ coactRight M) ▷
            (Aᘁ : C) ⊗≫ ((Aᘁ : C) ⊗ M.X) ◁ evaluationTwisted θ A ⊗≫ 𝟙 _ := by
      unfold crossingBar; monoidal
    _ = 𝟙 _ ⊗≫ (M.X ◁ u ≫ (coactLeft M ≫ A ◁ coactRight M) ▷ (Aᘁ : C)) ⊗≫
          (u ▷ (M.X ⊗ (A ⊗ (Aᘁ : C))) ≫ (Aᘁ : C) ◁ M.X ◁ evaluationTwisted θ A) ⊗≫ 𝟙 _ := by
      rw [hK, Category.assoc, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ coactLeft M ▷ A ⊗≫ A ◁ (coactRight M ▷ A ≫ (α_ M.X A A).hom ≫
          M.X ◁ (A ◁ u ≫ evaluationTwisted θ A) ≫ (ρ_ M.X).hom) ⊗≫ u ▷ M.X := by
      rw [whisker_exchange, ← whisker_exchange u]; monoidal
    _ = _ := by
      rw [he, coactRight_form, crossing, act_coactLeft]; monoidal

omit [RightRigidCategory C] [IsCommMonObj A] [Preadditive C] in
/-- The weights of the datum act trivially from the right. -/
theorem actRightBy_one (M : LocalMod A) :
    actRightBy M.act (𝟙 A) ≫ actRightBy M.act (𝟙 A) = 𝟙 M.X := by
  rw [actRightBy_id M.act_one, Category.comp_id]

omit [RightRigidCategory C] [IsCommMonObj A] [Preadditive C] in
/-- The weights of the datum act trivially from the left. -/
theorem actLeftBy_one (M : LocalMod A) :
    actLeftBy (leftAct M) (𝟙 A) ≫ actLeftBy (leftAct M) (𝟙 A) = 𝟙 M.X := by
  rw [actLeftBy_id (one_leftAct M), Category.comp_id]

variable {M : LocalMod A} {b : (Aᘁ : C) ⊗ M.X ⟶ M.X ⊗ (Aᘁ : C)}
  {b' : M.X ⊗ (Aᘁ : C) ⟶ (Aᘁ : C) ⊗ M.X}
  (hb : pairingMapRight A ε[A] ▷ M.X ≫ b = crossingBar M ≫ M.X ◁ pairingMapRight A ε[A])
  (hb' : M.X ◁ pairingMapRight A ε[A] ≫ b' = crossing M ≫ pairingMapRight A ε[A] ▷ M.X)

omit [Preadditive C] in
include hb hb' hA in
/-- The bent crossings are inverse on the left. -/
theorem bent_comp_bentBar :
    b ≫ (actRightBy M.act (𝟙 A) ≫ actRightBy M.act (𝟙 A)) ▷ (Aᘁ : C) ≫ b' =
      contraction (dualActLeft μ[A]) (leftAct M) ≫
        (Aᘁ : C) ◁ (actLeftBy (leftAct M) (𝟙 A) ≫ actLeftBy (leftAct M) (𝟙 A)) := by
  have h := contraction_natural (pairingMapRight_dualActLeft (A := A)) (l := leftAct M)
    (l' := leftAct M) (g := 𝟙 M.X) (by simp)
  rw [tensorHom_id] at h
  refine eq_of_whiskerRight_comp_eq ?_
  rw [actRightBy_one, actLeftBy_one, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id, h, reassoc_of% hb, hb',
    reassoc_of% crossingBar_crossing M hA]

omit [Preadditive C] in
include hb hb' hA hθ hs in
/-- The bent crossings are inverse on the right. -/
theorem bentBar_comp_bent :
    b' ≫ (Aᘁ : C) ◁ (actLeftBy (leftAct M) (𝟙 A) ≫ actLeftBy (leftAct M) (𝟙 A)) ≫ b =
      contraction M.act (dualActRight θ μ[A]) ≫
        (actRightBy M.act (𝟙 A) ≫ actRightBy M.act (𝟙 A)) ▷ (Aᘁ : C) := by
  have h := contraction_natural (r := M.act) (r' := M.act) (f := 𝟙 M.X) (by simp)
    (pairingMapRight_dualActRight hθ hs)
  rw [id_tensorHom] at h
  refine eq_of_whiskerLeft_comp_eq ?_
  rw [actRightBy_one, actLeftBy_one, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id, h, reassoc_of% hb', hb,
    reassoc_of% crossing_crossingBar M hA]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **A local module as a bimodule with crossings** of the datum of `A`. -/
def localObject (M : LocalMod A) : (datum A hk hθ hs hA).CrossingObject where
  X := M.X
  bimodule := localBimodule M
  tau _ := crossing M
  tauBar _ := crossingBar M
  contraction_tau _ := contraction_crossing M hA
  tau_contraction i := by
    rw [datum_actAt hk hθ hs hA i]
    exact crossing_contraction M hA
  contraction_tauBar i := by
    rw [datum_actAt hk hθ hs hA i]
    exact contraction_crossingBar M hA
  tauBar_contraction _ := crossingBar_contraction M hA
  tau_left _ := actFirstLeft_crossing M
  tau_right i := by
    rw [datum_actAt hk hθ hs hA i]
    exact actSecondRight_crossing M
  tau_right_other i := by
    rw [datum_actAt hk hθ hs hA i.rev]
    exact actSecondRight_crossing_other M _
  tauBar_left _ := actFirstLeft_crossingBar M
  tauBar_right i := by
    rw [datum_actAt hk hθ hs hA i]
    exact actSecondRight_crossingBar M
  tauBar_right_other i := by
    rw [datum_actAt hk hθ hs hA i.rev]
    exact actFirstRight_crossingBar M _
  slide_fst := by
    rw [datum_weightLeft hk hθ hs hA]
    exact crossing_slide_fst M hA
  slide_snd := by
    rw [datum_weightLeft hk hθ hs hA, datum_weightAt hk hθ hs hA]
    exact crossing_slide_snd M hA
  slide_third := by
    rw [datum_weightAt hk hθ hs hA]
    exact crossing_slide_third M hA
  tau_tauBar i := by
    have h : crossing M ≫ 𝟙 A ▷ M.X ≫ crossingBar M = contraction M.act μ[A] ≫ M.X ◁ 𝟙 A := by
      simp [crossing_crossingBar M hA]
    rw [datum_weightAt hk hθ hs hA, datum_weightLeftInv hk hθ hs hA]
    exact h
  tauBar_tau i := by
    have h : crossingBar M ≫ M.X ◁ 𝟙 A ≫ crossing M =
        contraction μ[A] (leftAct M) ≫ 𝟙 A ▷ M.X := by
      simp [crossingBar_crossing M hA]
    rw [datum_actAt hk hθ hs hA i, datum_weightLeft hk hθ hs hA, datum_weightAtInv hk hθ hs hA]
    exact h
  bend_tau_tauBar _ := bent_comp_bentBar hA (pairingMapRight_bendCrossing hk hθ hs hA M)
    (pairingMapRight_bendCrossingBar hk hθ hs hA M)
  bend_tauBar_tau i := by
    rw [datum_actAt hk hθ hs hA i]
    exact bentBar_comp_bent hθ hs hA (pairingMapRight_bendCrossing hk hθ hs hA M)
      (pairingMapRight_bendCrossingBar hk hθ hs hA M)

end Datum

end FurtherNotions.CommutativeDatum
