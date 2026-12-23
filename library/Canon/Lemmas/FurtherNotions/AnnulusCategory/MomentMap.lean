/-
The moment maps of a braided module category come from the category of the annulus.
-/
import Canon.Lemmas.Checks.CoendAlgebra.MomentMapProduct
import Canon.Lemmas.FactorizationHomology.LeftActionOfRight
import Canon.Lemmas.FurtherNotions.AnnulusCategory.Annulus
import Canon.Lemmas.FurtherNotions.AnnulusCategory.CoendMaps

/-!
# The category of the annulus acts through the moment maps

Let `(M, E)` be a braided module category over `A` with internal Homs, and `F` the coend algebra of
`A`.  The discs of the annulus act on `M`: a disc `a` acts as `a`, and its loop as `E`.  The action
identifies the moment map of an object `N`, given by an explicit formula, with the map
`F = End(𝟙) ⟶ End(N)` that the action of the annulus induces.

## Main definitions

* `FurtherNotions.AnnulusCategory.annulusAction F E`: the action of the annulus.

## Main results

* `FurtherNotions.AnnulusCategory.isMomentMap_iff_annulusAction`: the moment map of an object is the map
  that the action of the annulus induces.
* `FurtherNotions.AnnulusCategory.annulusAction_inc`: discs act as they do in `M`.
* `FurtherNotions.AnnulusCategory.annulusAction_loop`: their loops act as `E`.
-/

open CategoryTheory MonoidalCategory MonoidalRightAction BraidedCategory MonObj
open TensorCat TensorCat.DrinfeldCenter
open FactorizationHomology.Bridge (leftActionOfRight)
open Checks.MomentMap
open scoped CategoryTheory.Obj

universe v u u'

noncomputable section

namespace FurtherNotions.AnnulusCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]

/-- The contraction of `V* ⊗ V` with the loop of `V*` at an object. -/
def contraction (E : BraidedModuleCategory A M) (P : M) (V : A) [HasRightDual V] :
    P ⊙ᵣ ((Vᘁ : A) ⊗ V) ⟶ P :=
  (αᵣ P (Vᘁ : A) V).hom ≫ (E.aut P (Vᘁ : A)).hom ⊵ᵣ V ≫ (αᵣ P (Vᘁ : A) V).inv ≫
    P ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ P).hom

/-- The contraction is natural in the object. -/
theorem contraction_naturality (E : BraidedModuleCategory A M) {P Q : M} (g : P ⟶ Q)
    (V : A) [HasRightDual V] :
    g ⊵ᵣ ((Vᘁ : A) ⊗ V) ≫ contraction E Q V = contraction E P V ≫ g := by
  have h := E.aut_naturality g (𝟙 (Vᘁ : A))
  rw [actionHom_id] at h
  simp only [contraction, actionHomLeft_tensor, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← comp_actionHomLeft_assoc, h, comp_actionHomLeft_assoc,
    actionUnitIso_hom_naturality, action_exchange_assoc, actionHomLeft_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The contraction at an object acted on is the contraction at the object, braided with it. -/
theorem contraction_act (E : BraidedModuleCategory A M) (N : M) (Z V : A) [HasRightDual V] :
    N ⊴ᵣ (β_ Z ((Vᘁ : A) ⊗ V)).hom ≫ (αᵣ N ((Vᘁ : A) ⊗ V) Z).hom ≫ contraction E N V ⊵ᵣ Z =
      N ⊴ᵣ (fieldGoal Z V ≫ (β_ ((Vᘁ : A) ⊗ V) Z).hom) ≫ (αᵣ N Z ((Vᘁ : A) ⊗ V)).hom ≫
        contraction E (N ⊙ᵣ Z) V := by
  let X : A := (Vᘁ : A)
  let H := (E.aut N X).hom
  have hmove : ∀ {P P' : A} (g : P ⟶ P'), (αᵣ N P V).hom ≫ (N ⊴ᵣ g) ⊵ᵣ V =
      N ⊴ᵣ (g ▷ V) ≫ (αᵣ N P' V).hom := fun g => by simp [actionHomRight_whiskerRight]
  have hend : (αᵣ N (Z ⊗ X) V).hom ≫ (αᵣ N Z X).hom ⊵ᵣ V ≫ (αᵣ (N ⊙ᵣ Z) X V).inv ≫
      (N ⊙ᵣ Z) ⊴ᵣ ε_ V X ≫ (ρᵣ (N ⊙ᵣ Z)).hom =
      N ⊴ᵣ ((α_ Z X V).hom ≫ Z ◁ ε_ V X ≫ (ρ_ Z).hom) := by
    rw [← actionHom_associator_assoc, actionHomRight_comp, actionHomRight_comp,
      whiskerRight_actionHomLeft, actionHom_rightUnitor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  have hstart : (αᵣ N Z (X ⊗ V)).hom ≫ (αᵣ (N ⊙ᵣ Z) X V).hom ≫ (αᵣ N Z X).inv ⊵ᵣ V =
      N ⊴ᵣ (α_ Z X V).inv ≫ (αᵣ N (Z ⊗ X) V).hom := by
    rw [← cancel_epi (N ⊴ᵣ (α_ Z X V).hom), actionHom_associator_assoc,
      hom_inv_actionHomLeft, Category.comp_id, actionHomRight_hom_inv_assoc]
  have hR : (αᵣ N Z (X ⊗ V)).hom ≫ contraction E (N ⊙ᵣ Z) V =
      N ⊴ᵣ ((α_ Z X V).inv ≫ (β_ X Z).inv ▷ V ≫ (α_ X Z V).hom) ≫
        (αᵣ N X (Z ⊗ V)).hom ≫ H ⊵ᵣ (Z ⊗ V) ≫ (αᵣ N X (Z ⊗ V)).inv ≫
        N ⊴ᵣ ((α_ X Z V).inv ≫ (β_ Z X).inv ▷ V ≫ (α_ Z X V).hom ≫ Z ◁ ε_ V X ≫ (ρ_ Z).hom) := by
    obtain ⟨B, hB⟩ : ∃ B, B = (αᵣ N X Z).hom ≫ H ⊵ᵣ Z ≫ (αᵣ N X Z).inv := ⟨_, rfl⟩
    have ha : (E.aut (N ⊙ᵣ Z) X).hom = (αᵣ N Z X).inv ≫ N ⊴ᵣ (β_ X Z).inv ≫ B ≫
        N ⊴ᵣ (β_ Z X).inv ≫ (αᵣ N Z X).hom := by
      simp only [E.aut_action, hB, H, Category.assoc]
    have hb := beside_beside H Z V
    rw [← hB] at hb
    change (αᵣ N Z (X ⊗ V)).hom ≫ (αᵣ (N ⊙ᵣ Z) X V).hom ≫ (E.aut (N ⊙ᵣ Z) X).hom ⊵ᵣ V ≫
      (αᵣ (N ⊙ᵣ Z) X V).inv ≫ (N ⊙ᵣ Z) ⊴ᵣ ε_ V X ≫ (ρᵣ (N ⊙ᵣ Z)).hom = _
    rw [ha]
    simp only [comp_actionHomLeft, Category.assoc]
    rw [reassoc_of% hstart, reassoc_of% hmove, reassoc_of% hb, reassoc_of% hmove, hend]
    simp only [actionHomRight_comp, Category.assoc]
  have hp : (β_ Z (X ⊗ V)).hom ≫ (α_ X V Z).hom =
      fieldGoal Z V ≫ (β_ (X ⊗ V) Z).hom ≫ (α_ Z X V).inv ≫
        (β_ X Z).inv ▷ V ≫ (α_ X Z V).hom ≫ X ◁ (β_ Z V).hom := by
    rw [fieldGoal, braiding_tensor_right_hom, braiding_tensor_left_hom]
    simp [X]
  have hq : (α_ X Z V).inv ≫ (β_ Z X).inv ▷ V ≫ (α_ Z X V).hom ≫ Z ◁ ε_ V X ≫ (ρ_ Z).hom =
      X ◁ (β_ Z V).hom ≫ (α_ X V Z).inv ≫ ε_ V X ▷ Z ≫ (λ_ Z).hom := by
    have hn := braiding_naturality_right Z (ε_ V X)
    rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at hn
    rw [← cancel_epi ((β_ Z X).hom ▷ V ≫ (α_ X Z V).hom), ← cancel_epi (α_ Z X V).inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      hom_inv_whiskerRight_assoc] at hn ⊢
    rw [← reassoc_of% hn]
    simp
  have hL := contraction_beside H (ε_ V X) Z
  refine (congrArg (N ⊴ᵣ (β_ Z (X ⊗ V)).hom ≫ ·) hL).trans ?_
  rw [actionHomRight_comp_assoc, hR, hq, ← actionHomRight_comp_assoc, hp]
  simp only [actionHomRight_comp, Category.assoc]
  rw [← reassoc_of% beside_natural H (β_ Z V).hom]

/-- The contractions form a dinatural family. -/
theorem contraction_dinatural (E : BraidedModuleCategory A M) (P : M) {V W : A} [HasRightDual V]
    [HasRightDual W] (f : V ⟶ W) :
    P ⊴ᵣ (rightAdjointMate f ▷ V) ≫ contraction E P V =
      P ⊴ᵣ ((Wᘁ : A) ◁ f) ≫ contraction E P W := by
  have h := E.aut_naturality (𝟙 P) (rightAdjointMate f)
  rw [id_actionHom] at h
  have h₂ := reassoc_of% beside_natural (E.aut P (Wᘁ : A)).hom f
  rw [contraction, contraction, ← h₂, actionHomRight_whiskerRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← comp_actionHomLeft_assoc, h, comp_actionHomLeft_assoc]
  have h₃ : (P ⊴ᵣ rightAdjointMate f) ⊵ᵣ V ≫ (αᵣ P (Vᘁ : A) V).inv =
      (αᵣ P (Wᘁ : A) V).inv ≫ P ⊴ᵣ (rightAdjointMate f ▷ V) := by simp
  rw [reassoc_of% h₃, ← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc,
    rightAdjointMate_comp_evaluation]

omit [BraidedCategory A] in
/-- An endomorphism of `N ⊙ᵣ a`, for `a` the dual of `b`, is made of the coevaluation and of its
contraction with `b`. -/
theorem coevaluation_contraction {N : M} {a b : A} [ExactPairing b a] (q : N ⊙ᵣ a ⟶ N ⊙ᵣ a) :
    N ⊴ᵣ ((ρ_ a).inv ≫ a ◁ η_ b a ≫ (α_ a b a).inv) ≫ (αᵣ N (a ⊗ b) a).hom ≫
      ((αᵣ N a b).hom ≫ q ⊵ᵣ b ≫ (αᵣ N a b).inv ≫ N ⊴ᵣ ε_ b a ≫ (ρᵣ N).hom) ⊵ᵣ a = q := by
  have hz : a ◁ η_ b a ≫ (α_ a b a).inv ≫ ε_ b a ▷ a ≫ (λ_ a).hom = (ρ_ a).hom := by
    rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [contraction_beside, ← actionHomRight_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, actionHomRight_comp N (ρ_ _).inv]
  rw [← reassoc_of% beside_natural q, ← actionHomRight_comp, hz, reassoc_of% beside_unit q,
    actionHomRight_inv_hom, Category.comp_id, actionHomRight_inv_hom_assoc]

variable (F : CoendAlgebra A)

/-- The contractions define an action of the coend algebra on every object. -/
theorem existsUnique_momentAct (E : BraidedModuleCategory A M) (P : M)
    [(actionLeft A P).IsLeftAdjoint] : ∃! a : P ⊙ᵣ F.X ⟶ P, ∀ (V : A) [HasRightDual V],
      P ⊴ᵣ F.ι V ≫ a = contraction E P V :=
  existsUnique_action_desc F _ fun f => contraction_dinatural E P f

variable (E : BraidedModuleCategory A M)

/-- The action of the coend algebra on an object of a braided module category: on `V* ⊗ V` the loop
of `V*` round the object, contracted with `V`. -/
def momentAct (P : M) [(actionLeft A P).IsLeftAdjoint] : P ⊙ᵣ F.X ⟶ P :=
  (existsUnique_momentAct F E P).choose

/-- The action of the coend algebra on its components. -/
theorem ι_momentAct (P : M) [(actionLeft A P).IsLeftAdjoint] (V : A) [HasRightDual V] :
    P ⊴ᵣ F.ι V ≫ momentAct F E P = contraction E P V :=
  (existsUnique_momentAct F E P).choose_spec.1 V

/-- The moment map of an object is adjunct to the action of the coend algebra. -/
theorem isMomentMap_iff (N : M) [(actionLeft A N).IsLeftAdjoint] (ρ : F.X ⟶ (internalEnd N).X) :
    IsMomentMap F N E.aut ρ ↔ N ⊴ᵣ ρ ≫ internalHomEv N N = momentAct F E N := by
  have h₁ : IsMomentMap F N E.aut ρ ↔ ∀ (V : A) [HasRightDual V],
      N ⊴ᵣ (F.ι V ≫ ρ) ≫ internalHomEv N N = contraction E N V :=
    and_iff_right fun f g => E.aut_naturality f g
  refine h₁.trans ⟨fun h => action_hom_ext F fun V _ => ?_, fun h V _ => ?_⟩
  · exact (actionHomRight_comp_assoc _ _ _ _).symm.trans ((h V).trans (ι_momentAct F E N V).symm)
  · exact (actionHomRight_comp_assoc _ _ _ _).trans
      ((congrArg (N ⊴ᵣ F.ι V ≫ ·) h).trans (ι_momentAct F E N V))

variable [∀ P : M, (actionLeft A P).IsLeftAdjoint]

/-- The action of the coend algebra is natural. -/
theorem momentAct_naturality {P Q : M} (g : P ⟶ Q) :
    g ⊵ᵣ F.X ≫ momentAct F E Q = momentAct F E P ≫ g := by
  refine action_hom_ext F fun V _ => ?_
  rw [action_exchange_assoc, ι_momentAct, reassoc_of% ι_momentAct F E P V, contraction_naturality]

/-- The adjunct of the action is a map of algebras, to the braided opposite of the internal
endomorphisms. -/
theorem exists_momentMap (P : M) : ∃ r : F.X ⟶ (actionLeft A P).rightAdjoint.obj P,
    P ⊴ᵣ r ≫ internalHomEv P P = momentAct F E P ∧
      F.one ≫ r = η[(actionLeft A P).rightAdjoint.obj P] ∧
        F.mul ≫ r = (r ⊗ₘ r) ≫ (β_ _ _).hom ≫ μ[(actionLeft A P).rightAdjoint.obj P] := by
  have h := homEquiv_comp_ev (momentAct F E P)
  obtain ⟨m, hm⟩ := exists_algebraMap E F P _ ((isMomentMap_iff F E P _).2 h)
  refine ⟨_, h, ?_, ?_⟩
  · rw [← hm]
    exact IsMonHom.one_hom m.hom
  · rw [← hm]
    exact IsMonHom.mul_hom m.hom

/-- The unit of the coend algebra acts trivially. -/
theorem one_momentAct (P : M) : P ⊴ᵣ F.one ≫ momentAct F E P = (ρᵣ P).hom := by
  obtain ⟨r, hr, h, -⟩ := exists_momentMap F E P
  rw [← hr, ← actionHomRight_comp_assoc, h]
  exact homEquiv_comp_ev (ρᵣ P).hom

/-- A product of the coend algebra acts by the second factor first. -/
theorem mul_momentAct (P : M) : P ⊴ᵣ F.mul ≫ momentAct F E P =
    P ⊴ᵣ (β_ F.X F.X).hom ≫ (αᵣ P F.X F.X).hom ≫ momentAct F E P ⊵ᵣ F.X ≫ momentAct F E P := by
  obtain ⟨r, hr, -, h⟩ := exists_momentMap F E P
  let R := (actionLeft A P).rightAdjoint.obj P
  have hm : P ⊴ᵣ μ[R] ≫ internalHomEv P P =
      (αᵣ P R R).hom ≫ internalHomEv P P ⊵ᵣ R ≫ internalHomEv P P := homEquiv_comp_ev _
  have h₂ := product_ev (internalHomEv P P) _ hm r r
  rw [hr] at h₂
  rw [← hr, ← actionHomRight_comp_assoc, h, hr]
  exact h₂

/-- The action on an object on which `Z` has acted is the one on the object, past `Z`. -/
theorem momentAct_act [∀ X : A, (tensorLeft X).IsLeftAdjoint] (P : M) (Z : A) :
    P ⊴ᵣ (β_ Z F.X).hom ≫ (αᵣ P F.X Z).hom ≫ momentAct F E P ⊵ᵣ Z =
      P ⊴ᵣ ((pass F Z).inv ≫ (β_ F.X Z).hom) ≫ (αᵣ P Z F.X).hom ≫
        momentAct F E (P ⊙ᵣ Z) := by
  refine action_tensor_hom_ext F fun V _ => ?_
  have h₁ : Z ◁ F.ι V ≫ (pass F Z).inv ≫ (β_ F.X Z).hom =
      fieldGoal Z V ≫ (β_ ((Vᘁ : A) ⊗ V) Z).hom ≫ Z ◁ F.ι V := by
    rw [reassoc_of% whiskerLeft_ι_pass_inv F Z V, braiding_naturality_left]
  have h₂ : P ⊴ᵣ (F.ι V ▷ Z) ≫ (αᵣ P F.X Z).hom =
      (αᵣ P ((Vᘁ : A) ⊗ V) Z).hom ≫ (P ⊴ᵣ F.ι V) ⊵ᵣ Z := by simp
  have h₃ : P ⊴ᵣ (Z ◁ F.ι V) ≫ (αᵣ P Z F.X).hom =
      (αᵣ P Z ((Vᘁ : A) ⊗ V)).hom ≫ (P ⊙ᵣ Z) ⊴ᵣ F.ι V := by simp
  calc _ = P ⊴ᵣ (β_ Z ((Vᘁ : A) ⊗ V)).hom ≫ (αᵣ P ((Vᘁ : A) ⊗ V) Z).hom ≫
        contraction E P V ⊵ᵣ Z := by
        rw [← actionHomRight_comp_assoc, braiding_naturality_right, actionHomRight_comp_assoc,
          reassoc_of% h₂, ← comp_actionHomLeft, ι_momentAct]
    _ = _ := by
        rw [contraction_act, ← actionHomRight_comp_assoc, h₁]
        simp only [actionHomRight_comp, Category.assoc]
        rw [reassoc_of% h₃, ι_momentAct]

attribute [local instance] leftActionOfRight

/-- The coend algebra, as an algebra of the Drinfeld centre, acts on the objects of a braided module
category. -/
def momentAction [∀ X : A, (tensorLeft X).IsLeftAdjoint] : CentralAction (central F) M where
  act P := momentAct F E P
  naturality g := momentAct_naturality F E g
  one P := (congrArg (P ⊴ᵣ · ≫ momentAct F E P) (Category.id_comp F.one)).trans
    (one_momentAct F E P)
  mul P := (congrArg (P ⊴ᵣ · ≫ momentAct F E P) (Category.id_comp F.mul)).trans
    ((mul_momentAct F E P).trans (Category.assoc _ _ _).symm)
  halfBraiding Z P := by
    change (P ⊴ᵣ (β_ F.X Z).hom ≫ (αᵣ P Z F.X).hom) ≫ momentAct F E (P ⊙ᵣ Z) =
      P ⊴ᵣ (pass F Z).hom ≫ (P ⊴ᵣ (β_ Z F.X).hom ≫ (αᵣ P F.X Z).hom) ≫
        momentAct F E P ⊵ᵣ Z
    rw [Category.assoc, Category.assoc, momentAct_act, actionHomRight_comp_assoc,
      actionHomRight_hom_inv_assoc]

/-- The discs of the annulus act on a braided module category: a disc as it does in the module
category, and a map of discs through the moment maps. -/
@[instance_reducible]
def annulusAction [∀ X : A, (tensorLeft X).IsLeftAdjoint] : MonoidalLeftAction (Annulus F) M :=
  (momentAction F E).action

section Annulus

variable [∀ X : A, (tensorLeft X).IsLeftAdjoint]

/-- **The moment maps are those of the annulus.**  For an object `N` of a braided module category
the moment map from the coend algebra `F` to the internal endomorphisms of `N` is the map that the
action of the annulus on `N` induces on the internal endomorphisms `F` of its unit. -/
theorem isMomentMap_iff_annulusAction (N : M) (ρ : F.X ⟶ (internalEnd N).X) :
    IsMomentMap F N E.aut ρ ↔ N ⊴ᵣ ρ ≫ internalHomEv N N =
      (annulusAction F E).actionHomLeft (unitMap (central F)) N ≫ (ρᵣ N).hom :=
  (isMomentMap_iff F E N ρ).trans (Eq.congr_right ((momentAction F E).map_unitMap N).symm)

/-- The maps of the discs of the annulus that come from `A` act as they do in the module
category. -/
theorem annulusAction_inc {a b : A} (f : a ⟶ b) (N : M) :
    (annulusAction F E).actionHomLeft
      (FreeMod.inc f : (FreeMod.of a : Annulus F) ⟶ FreeMod.of b) N = N ⊴ᵣ f :=
  (momentAction F E).map_inc f N

/-- A disc that goes once round the annulus acts by the automorphism `E` of the braided module
category. -/
theorem annulusAction_loop (V : A) [HasRightDual V] (N : M) :
    (annulusAction F E).actionHomLeft (loop F V) N = (E.aut N (Vᘁ : A)).hom := by
  let X : A := (Vᘁ : A)
  change N ⊴ᵣ ((ρ_ X).inv ≫ X ◁ η_ V X ≫ (α_ X V X).inv ≫ F.ι V ▷ X ≫ (β_ X F.X).inv) ≫
    (N ⊴ᵣ (β_ X F.X).hom ≫ (αᵣ N F.X X).hom) ≫ momentAct F E N ⊵ᵣ X = _
  have h : ∀ {Y Y' : A} (g : Y ⟶ Y'), N ⊴ᵣ (g ▷ X) ≫ (αᵣ N Y' X).hom =
      (αᵣ N Y X).hom ≫ (N ⊴ᵣ g) ⊵ᵣ X := fun g => by simp
  refine Eq.trans ?_ (coevaluation_contraction (b := V) (E.aut N X).hom)
  simp only [actionHomRight_comp, Category.assoc]
  rw [actionHomRight_inv_hom_assoc, reassoc_of% h (F.ι V), ← comp_actionHomLeft, ι_momentAct]
  rfl

end Annulus

end FurtherNotions.AnnulusCategory

end
