/-
The moment map of a puncture comes from the category of the annulus.
-/
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Lemmas.FurtherNotions.AnnulusCategory.Annulus
import Canon.Lemmas.FurtherNotions.AnnulusCategory.CoendMaps
import Canon.Lemmas.FurtherNotions.AnnulusCategory.PunctureContraction
import Canon.Lemmas.FurtherNotions.AnnulusCategory.PunctureLaws
import Canon.Lemmas.FurtherNotions.AnnulusCategory.RightAction

/-!
# The category of the annulus acts near a puncture

Let `M` be a right module category over `A` with internal Homs, and let `Γ m a` carry the disc `a`
once round a puncture.  The discs of the annulus act on `M` from the right.  The moment map of the
puncture at an object `O`, that of the conjugate of `Γ` along duality, is the map
`F = End(𝟙) ⟶ End(O)` that this action induces.

## Main definitions

* `FurtherNotions.AnnulusCategory.punctureAction F h`: the action of the annulus.

## Main results

* `FurtherNotions.AnnulusCategory.isMomentMap_iff_punctureAction`: the moment map of a puncture is the
  map that the action of the annulus induces.
* `FurtherNotions.AnnulusCategory.punctureAction_inc`: discs act as they do in `M`.
* `FurtherNotions.AnnulusCategory.punctureAction_loop`: their loops act as the inverse of `Γ`.
-/

open CategoryTheory MonoidalCategory MonoidalRightAction BraidedCategory MonObj
open TensorCat TensorCat.DrinfeldCenter
open FactorizationHomology.Bridge (leftActionOfRight)
open Supplements (IsAnnulusModule)
open scoped CategoryTheory.Obj

universe v u u'

noncomputable section

namespace FurtherNotions.AnnulusCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]
  {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a} (F : CoendAlgebra A)

attribute [local instance] leftActionOfRight

variable (h : IsAnnulusModule fun (a : A) (m : M) => (Γ m a).symm)

include h in
/-- The contractions define an action of the coend algebra on every object. -/
theorem existsUnique_punctureAct (P : M) [(actionLeft A P).IsLeftAdjoint] :
    ∃! a : P ⊙ᵣ F.X ⟶ P, ∀ (V : A) [HasRightDual V],
      P ⊴ᵣ F.ι V ≫ a = punctureContraction Γ P V :=
  existsUnique_action_desc F _ fun f => punctureContraction_dinatural (loop_naturality h) P f

/-- The action of the coend algebra on an object near a puncture: on `V* ⊗ V` the loop of `V`,
contracted with `V*`. -/
def punctureAct (P : M) [(actionLeft A P).IsLeftAdjoint] : P ⊙ᵣ F.X ⟶ P :=
  (existsUnique_punctureAct F h P).choose

/-- The action of the coend algebra on its components. -/
theorem ι_punctureAct (P : M) [(actionLeft A P).IsLeftAdjoint] (V : A) [HasRightDual V] :
    P ⊴ᵣ F.ι V ≫ punctureAct F h P = punctureContraction Γ P V :=
  (existsUnique_punctureAct F h P).choose_spec.1 V

variable [∀ P : M, (actionLeft A P).IsLeftAdjoint]

/-- The action of the coend algebra is natural. -/
theorem punctureAct_naturality {P Q : M} (g : P ⟶ Q) :
    g ⊵ᵣ F.X ≫ punctureAct F h Q = punctureAct F h P ≫ g := by
  refine action_hom_ext F fun V _ => ?_
  rw [action_exchange_assoc, ι_punctureAct, reassoc_of% ι_punctureAct F h P V,
    punctureContraction_naturality (loop_naturality h)]

/-- A product of the coend algebra acts by one factor after the other. -/
theorem mul_punctureAct (P : M) : P ⊴ᵣ F.mul ≫ punctureAct F h P =
    (αᵣ P F.X F.X).hom ≫ punctureAct F h P ⊵ᵣ F.X ≫ punctureAct F h P := by
  refine action_pair_hom_ext F fun V W _ _ => ?_
  let l : ((Wᘁ : A) ⊗ (Vᘁ : A)) ⊗ (V ⊗ W) ⟶ F.X :=
    @CoendAlgebra.ι A _ _ _ F (V ⊗ W) hasRightDualTensor
  have hl : P ⊴ᵣ l ≫ punctureAct F h P =
      @punctureContraction A M _ _ _ _ Γ P (V ⊗ W) hasRightDualTensor :=
    @ι_punctureAct A _ _ _ M _ _ Γ F h P _ (V ⊗ W) hasRightDualTensor
  have hm : (F.ι V ⊗ₘ F.ι W) ≫ F.mul = coendBraid (Vᘁ : A) V (Wᘁ : A) W ≫ l := F.mul_ι V W
  have hα : P ⊴ᵣ (F.ι V ⊗ₘ F.ι W) ≫ (αᵣ P F.X F.X).hom =
      (αᵣ P ((Vᘁ : A) ⊗ V) ((Wᘁ : A) ⊗ W)).hom ≫ ((P ⊴ᵣ F.ι V) ⊙ᵣₘ F.ι W) := by
    have := actionAssocIso_hom_naturality (𝟙 P) (F.ι V) (F.ι W)
    simpa only [id_actionHom] using this
  rw [← actionHomRight_comp_assoc, hm, actionHomRight_comp_assoc, hl,
    punctureContraction_mul (loop_naturality h) (loop_act h) (loop_tensor h), reassoc_of% hα,
    actionHom_def, Category.assoc, action_exchange_assoc, ← comp_actionHomLeft_assoc,
    ι_punctureAct, ι_punctureAct]

/-- The action on an object, beside `Z`, is the one on the object on which `Z` has acted. -/
theorem punctureAct_act [∀ X : A, (tensorLeft X).IsLeftAdjoint] (P : M) (Z : A) :
    P ⊴ᵣ (pass F Z).inv ≫ (αᵣ P F.X Z).hom ≫ punctureAct F h P ⊵ᵣ Z =
      (αᵣ P Z F.X).hom ≫ punctureAct F h (P ⊙ᵣ Z) := by
  refine action_tensor_hom_ext F fun V _ => ?_
  have h₂ : P ⊴ᵣ (F.ι V ▷ Z) ≫ (αᵣ P F.X Z).hom =
      (αᵣ P ((Vᘁ : A) ⊗ V) Z).hom ≫ (P ⊴ᵣ F.ι V) ⊵ᵣ Z := by simp
  have h₃ : P ⊴ᵣ (Z ◁ F.ι V) ≫ (αᵣ P Z F.X).hom =
      (αᵣ P Z ((Vᘁ : A) ⊗ V)).hom ≫ (P ⊙ᵣ Z) ⊴ᵣ F.ι V := by simp
  rw [← actionHomRight_comp_assoc, whiskerLeft_ι_pass_inv, actionHomRight_comp_assoc,
    reassoc_of% h₂, ← comp_actionHomLeft, ι_punctureAct, reassoc_of% h₃, ι_punctureAct,
    punctureContraction_act (loop_naturality h) (loop_act h)]

/-- The coend algebra, as an algebra of the Drinfeld centre, acts on the objects near a puncture. -/
def punctureCentralAction [∀ X : A, (tensorLeft X).IsLeftAdjoint] :
    RightCentralAction (central F) M where
  act P := punctureAct F h P
  naturality g := punctureAct_naturality F h g
  one P := by
    have h₁ : P ⊴ᵣ F.one ≫ punctureAct F h P = (ρᵣ P).hom := by
      rw [F.one_eq, actionHomRight_comp_assoc]
      exact (congrArg (P ⊴ᵣ (λ_ (𝟙_ A)).inv ≫ ·) (ι_punctureAct F h P (𝟙_ A))).trans
        (punctureContraction_unit (loop_naturality h) (loop_tensor h) P)
    exact (congrArg (P ⊴ᵣ · ≫ punctureAct F h P) (Category.id_comp F.one)).trans h₁
  mul P := (congrArg (P ⊴ᵣ · ≫ punctureAct F h P) (Category.id_comp F.mul)).trans
    (mul_punctureAct F h P)
  halfBraiding P Z := by
    change (αᵣ P F.X Z).hom ≫ punctureAct F h P ⊵ᵣ Z =
      P ⊴ᵣ (pass F Z).hom ≫ (αᵣ P Z F.X).hom ≫ punctureAct F h (P ⊙ᵣ Z)
    rw [← punctureAct_act, actionHomRight_hom_inv_assoc]

variable [∀ X : A, (tensorLeft X).IsLeftAdjoint]

/-- The discs of the annulus act near a puncture from the right: a disc as it does in the module
category, and a map of discs through the loops round the puncture. -/
@[instance_reducible]
def punctureAction : MonoidalRightAction (Annulus F) M :=
  (punctureCentralAction F h).action

/-- **The moment map of a puncture is that of the annulus.**  Let `G` be the conjugate at `O` of the
loops `Γ` round the puncture.  The moment map of `G` at `O` is the map from `F` to the internal
endomorphisms of `O` that the action of the annulus on `O` induces on the internal endomorphisms `F`
of its unit. -/
theorem isMomentMap_iff_punctureAction (O : M) (G : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a)
    (hG : ∀ {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
      (f ⊙ᵣₘ g) ≫ (G m' a').hom = (G m a).hom ≫ (f ⊙ᵣₘ g))
    (hc : IsConjugateAt O Γ G) (ρ : F.X ⟶ (internalEnd O).X) :
    IsMomentMap F O G ρ ↔ O ⊴ᵣ ρ ≫ internalHomEv O O =
      (punctureAction F h).actionHomRight O (unitMap (central F)) ≫ (ρᵣ[A] O).hom := by
  have h₁ : IsMomentMap F O G ρ ↔ ∀ (V : A) [HasRightDual V],
      O ⊴ᵣ (F.ι V ≫ ρ) ≫ internalHomEv O O = punctureContraction Γ O V :=
    Iff.trans (and_iff_right fun f g => hG f g) (forall₂_congr fun V _ => by rw [hc V]; rfl)
  have h₂ : (punctureAction F h).actionHomRight O (unitMap (central F)) ≫ (ρᵣ[A] O).hom =
      punctureAct F h O := (punctureCentralAction F h).map_unitMap O
  refine h₁.trans ⟨fun e => ?_, fun e V _ => ?_⟩
  · refine Eq.trans (action_hom_ext F fun V _ => ?_) h₂.symm
    exact (actionHomRight_comp_assoc _ _ _ _).symm.trans ((e V).trans (ι_punctureAct F h O V).symm)
  · exact (actionHomRight_comp_assoc _ _ _ _).trans
      ((congrArg (O ⊴ᵣ F.ι V ≫ ·) (e.trans h₂)).trans (ι_punctureAct F h O V))

/-- The maps of the discs of the annulus that come from `A` act as they do in the module
category. -/
theorem punctureAction_inc (O : M) {a b : A} (f : a ⟶ b) :
    (punctureAction F h).actionHomRight O
      (FreeMod.inc f : (FreeMod.of a : Annulus F) ⟶ FreeMod.of b) = O ⊴ᵣ f :=
  (punctureCentralAction F h).map_inc O f

/-- A disc that goes once round the annulus acts by the inverse of its loop round the puncture. -/
theorem punctureAction_loop (O : M) (V : A) [HasRightDual V] :
    (punctureAction F h).actionHomRight O (loop F V) = (Γ O (Vᘁ : A)).inv := by
  have hb : F.ι V ▷ (Vᘁ : A) ≫ (β_ (Vᘁ : A) F.X).inv ≫ (pass F (Vᘁ : A)).inv =
      (α_ (Vᘁ : A) V (Vᘁ : A)).hom ≫ (Vᘁ : A) ◁ (β_ (Vᘁ : A) V).inv ≫
        (Vᘁ : A) ◁ (β_ V (Vᘁ : A)).inv ≫ (α_ (Vᘁ : A) V (Vᘁ : A)).inv ≫ F.ι V ▷ (Vᘁ : A) := by
    rw [braiding_inv_naturality_left_assoc, whiskerLeft_ι_pass_inv, fieldGoal,
      braiding_tensor_right_inv]
    simp
  have hι : O ⊴ᵣ (F.ι V ▷ (Vᘁ : A)) ≫ (αᵣ O F.X (Vᘁ : A)).hom ≫
      punctureAct F h O ⊵ᵣ (Vᘁ : A) =
        (αᵣ O ((Vᘁ : A) ⊗ V) (Vᘁ : A)).hom ≫ punctureContraction Γ O V ⊵ᵣ (Vᘁ : A) := by
    rw [← ι_punctureAct F h O V, comp_actionHomLeft]
    simp
  refine Eq.trans ?_ (coevaluation_punctureContraction (loop_naturality h) (loop_tensor h) O V)
  change O ⊴ᵣ ((ρ_ (Vᘁ : A)).inv ≫ (Vᘁ : A) ◁ η_ V (Vᘁ : A) ≫ (α_ (Vᘁ : A) V (Vᘁ : A)).inv ≫
    F.ι V ▷ (Vᘁ : A) ≫ (β_ (Vᘁ : A) F.X).inv) ≫ (αᵣ O (Vᘁ : A) F.X).hom ≫
      punctureAct F h (O ⊙ᵣ (Vᘁ : A)) = _
  rw [← punctureAct_act, ← actionHomRight_comp_assoc, ← hι, ← actionHomRight_comp_assoc]
  simp only [Category.assoc, hb, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]

end FurtherNotions.AnnulusCategory

end
