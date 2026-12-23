/-
Right actions of the free modules over a central commutative algebra.
-/
import Canon.Lemmas.FurtherNotions.AnnulusCategory.CentralAction

/-!
# Right module categories over the free modules of a central algebra

Let `L` be a commutative algebra of the Drinfeld centre of `C`, with underlying algebra `L₀`.  A
right module category `M` over `C` becomes one over the free `L₀`-modules when `L₀` acts on every
object of `M`, naturally and in such a way that the action on `P`, beside `Z`, is the one on
`P ⊙ᵣ Z` after `L₀` has moved past `Z` by the half-braiding.

## Main definitions

* `FurtherNotions.AnnulusCategory.RightCentralAction L M`: actions of `L₀` on the objects of `M`.
* `FurtherNotions.AnnulusCategory.RightCentralAction.action`: the right action of the free modules.
-/

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj
open TensorCat TensorCat.DrinfeldCenter TensorCat.CentralMod
open scoped CategoryTheory.Obj

universe v v' u u'

noncomputable section

namespace FurtherNotions.AnnulusCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (L : DrinfeldCenter C) [MonObj L]

/-- A right action of the algebra `L` of the Drinfeld centre on every object of the right module
category `M`, natural and compatible with the half-braiding. -/
structure RightCentralAction (M : Type u') [Category.{v'} M] [MonoidalRightAction C M] where
  /-- The action on `P`. -/
  act (P : M) : P ⊙ᵣ (forget C).obj L ⟶ P
  /-- The actions are natural. -/
  naturality {P Q : M} (g : P ⟶ Q) : g ⊵ᵣ (forget C).obj L ≫ act Q = act P ≫ g
  /-- The unit of the algebra acts trivially. -/
  one (P : M) : P ⊴ᵣ η[(forget C).obj L] ≫ act P = (ρᵣ P).hom
  /-- A product acts by one factor after the other. -/
  mul (P : M) : P ⊴ᵣ μ[(forget C).obj L] ≫ act P =
    (αᵣ P _ _).hom ≫ act P ⊵ᵣ (forget C).obj L ≫ act P
  /-- The action on `P`, beside `Z`, is the one on `P ⊙ᵣ Z`, past `Z`. -/
  halfBraiding (P : M) (Z : C) : (αᵣ P _ Z).hom ≫ act P ⊵ᵣ Z =
    P ⊴ᵣ (halfBraiding L Z).hom ≫ (αᵣ P Z _).hom ≫ act (P ⊙ᵣ Z)

namespace RightCentralAction

variable {L} {M : Type u'} [Category.{v'} M] [MonoidalRightAction C M] (m : RightCentralAction L M)

/-- How a map of free modules acts on an object: as the map `V ⟶ W ⊗ L₀`, followed by the action of
the algebra. -/
def map (P : M) {V W : FreeMod ((forget C).obj L)} (f : V ⟶ W) : P ⊙ᵣ V.obj ⟶ P ⊙ᵣ W.obj :=
  P ⊴ᵣ f.hom ≫ (αᵣ P W.obj _).hom ≫ m.act (P ⊙ᵣ W.obj)

/-- The map of free modules given by a morphism acts as the morphism. -/
theorem map_inc (P : M) {V W : C} (f : V ⟶ W) :
    m.map P (FreeMod.inc f : FreeMod.of V ⟶ FreeMod.of W) = P ⊴ᵣ f := by
  have h : P ⊴ᵣ FreeMod.unit ((forget C).obj L) W ≫ (αᵣ P W _).hom ≫ m.act (P ⊙ᵣ W) = 𝟙 _ := by
    rw [FreeMod.unit, actionHomRight_comp, whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [m.one, ← actionHom_rightUnitor, actionHomRight_inv_hom]
  rw [map, FreeMod.inc_hom, actionHomRight_comp, Category.assoc, h, Category.comp_id]

/-- The map from the free module on the algebra to the unit acts by the action of the algebra. -/
theorem map_unitMap (P : M) : m.map P (unitMap L) ≫ (ρᵣ P).hom = m.act P := by
  change (P ⊴ᵣ (λ_ ((forget C).obj L)).inv ≫ (αᵣ P (𝟙_ C) _).hom ≫ m.act (P ⊙ᵣ 𝟙_ C)) ≫ _ = _
  rw [Category.assoc, Category.assoc, ← m.naturality, ← actionHom_leftUnitor_assoc,
    actionHomRight_inv_hom_assoc]

/-- The maps of free modules act naturally. -/
theorem map_naturality {P Q : M} (g : P ⟶ Q) {V W : FreeMod ((forget C).obj L)} (f : V ⟶ W) :
    g ⊵ᵣ V.obj ≫ m.map Q f = m.map P f ≫ g ⊵ᵣ W.obj := by
  simp only [map, Category.assoc, ← m.naturality]
  rw [← action_exchange_assoc, actionHomLeft_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Multiplying in the free module and then acting is acting twice. -/
theorem act_actionHomRight (P : M) (U : C) :
    P ⊴ᵣ FreeMod.act ((forget C).obj L) U ≫ (αᵣ P U _).hom ≫ m.act (P ⊙ᵣ U) =
      (αᵣ P (U ⊗ _) _).hom ≫ ((αᵣ P U _).hom ≫ m.act (P ⊙ᵣ U)) ⊵ᵣ (forget C).obj L ≫
        m.act (P ⊙ᵣ U) := by
  rw [FreeMod.act, actionHomRight_comp, whiskerRight_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_actionHomLeft]
  rw [m.mul, actionHom_associator_assoc]

/-- A composite acts as the composite. -/
theorem map_comp (P : M) {V W U : FreeMod ((forget C).obj L)} (f : V ⟶ W) (g : W ⟶ U) :
    m.map P (f ≫ g) = m.map P f ≫ m.map P g := by
  have h : P ⊴ᵣ (g.hom ▷ (forget C).obj L) ≫ (αᵣ P (U.obj ⊗ _) _).hom =
      (αᵣ P W.obj _).hom ≫ (P ⊴ᵣ g.hom) ⊵ᵣ (forget C).obj L := by
    rw [actionHomRight_whiskerRight]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hn := m.naturality (m.map P g)
  simp only [map, comp_actionHomLeft, Category.assoc] at hn
  simp only [map, FreeMod.comp_hom, actionHomRight_comp, Category.assoc]
  rw [m.act_actionHomRight, reassoc_of% h, comp_actionHomLeft, Category.assoc, hn]

omit [MonObj L] in
/-- The inverse associator acts by the associators of the action. -/
theorem associator_inv_actionHomRight (P : M) (W U : C) :
    P ⊴ᵣ (α_ W U ((forget C).obj L)).inv ≫ (αᵣ P (W ⊗ U) _).hom =
      (αᵣ P W (U ⊗ _)).hom ≫ (αᵣ (P ⊙ᵣ W) U _).hom ≫ (αᵣ P W U).inv ⊵ᵣ (forget C).obj L := by
  rw [← cancel_epi (P ⊴ᵣ (α_ W U ((forget C).obj L)).hom), actionHomRight_hom_inv_assoc,
    actionHom_associator_assoc, hom_inv_actionHomLeft, Category.comp_id]

/-- A map of free modules whiskered on the left acts on the object on which the other factor has
acted. -/
theorem map_whiskerLeft (P : M) (U : FreeMod ((forget C).obj L)) {V W : FreeMod ((forget C).obj L)}
    (f : V ⟶ W) : m.map P (U ◁ f) =
      (αᵣ P U.obj V.obj).hom ≫ m.map (P ⊙ᵣ U.obj) f ≫ (αᵣ P U.obj W.obj).inv := by
  rw [map, whiskerLeft_hom, actionHomRight_comp, whiskerRight_actionHomLeft]
  simp only [Category.assoc, tensorObj_obj]
  rw [reassoc_of% associator_inv_actionHomRight P U.obj W.obj, Iso.inv_hom_id_assoc, m.naturality]
  simp only [map, Category.assoc]

/-- Moving the algebra past `U` and then acting is acting beside `U`. -/
theorem slide_actionHomRight (P : M) (W U : C) :
    P ⊴ᵣ slide L W U ≫ (αᵣ P (W ⊗ U) _).hom ≫ m.act (P ⊙ᵣ (W ⊗ U)) =
      (αᵣ P (W ⊗ _) U).hom ≫ ((αᵣ P W _).hom ≫ m.act (P ⊙ᵣ W)) ⊵ᵣ U ≫ (αᵣ P W U).inv := by
  rw [slide, actionHomRight_comp, actionHomRight_comp, whiskerRight_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% associator_inv_actionHomRight P W U, Iso.inv_hom_id_assoc, m.naturality,
    ← reassoc_of% m.halfBraiding (P ⊙ᵣ W) U, actionHom_associator_assoc, comp_actionHomLeft,
    Category.assoc]

/-- A map of free modules whiskered on the right acts beside. -/
theorem map_whiskerRight (P : M) {V W : FreeMod ((forget C).obj L)} (f : V ⟶ W)
    (U : FreeMod ((forget C).obj L)) : m.map P (f ▷ U) =
      (αᵣ P V.obj U.obj).hom ≫ m.map P f ⊵ᵣ U.obj ≫ (αᵣ P W.obj U.obj).inv := by
  rw [map, whiskerRight_hom, actionHomRight_comp, actionHomRight_whiskerRight]
  simp only [Category.assoc, tensorObj_obj]
  rw [m.slide_actionHomRight]
  simp only [map, comp_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]

/-- The free modules over `L` act on the module category from the right: the free module on `V` as
`V`, and a map by the action of the algebra. -/
@[instance_reducible]
def action [IsCommMonObj L] : MonoidalRightAction (FreeMod ((forget C).obj L)) M where
  actionObj P V := P ⊙ᵣ V.obj
  actionHomRight P _ _ f := m.map P f
  actionHomLeft g V := g ⊵ᵣ V.obj
  actionAssocIso P V W := αᵣ P V.obj W.obj
  actionUnitIso P := ρᵣ P
  actionHom_def _ _ := rfl
  actionHomRight_id V P := by
    rw [← FreeMod.inc_id]
    exact (m.map_inc _ _).trans (actionHomRight_id _ _)
  id_actionHomLeft V P := id_actionHomLeft V.obj P
  actionHom_comp f₁ f₂ g₁ g₂ := by
    change (f₁ ≫ f₂) ⊵ᵣ _ ≫ m.map _ (g₁ ≫ g₂) = (f₁ ⊵ᵣ _ ≫ m.map _ g₁) ≫ f₂ ⊵ᵣ _ ≫ m.map _ g₂
    rw [map_comp, comp_actionHomLeft, Category.assoc, Category.assoc,
      reassoc_of% m.map_naturality f₂ g₁]
  actionAssocIso_hom_naturality {P Q V V' W W'} f g h := by
    change (f ⊵ᵣ (V.obj ⊗ W.obj) ≫ m.map Q (g ▷ W ≫ V' ◁ h)) ≫ (αᵣ Q V'.obj W'.obj).hom =
      (αᵣ P V.obj W.obj).hom ≫ (f ⊵ᵣ V.obj ≫ m.map Q g) ⊵ᵣ W.obj ≫ m.map (Q ⊙ᵣ V'.obj) h
    rw [map_comp, map_whiskerRight, map_whiskerLeft]
    simp only [actionHomLeft_tensor, comp_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  actionUnitIso_hom_naturality f := actionUnitIso_hom_naturality f
  actionHomRight_whiskerRight f U P := m.map_whiskerRight P f U
  whiskerRight_actionHomLeft U _ _ f P := m.map_whiskerLeft P U f
  actionHom_associator U V W P :=
    (congrArg (· ≫ _) (m.map_inc P (α_ U.obj V.obj W.obj).hom)).trans
      (actionHom_associator U.obj V.obj W.obj P)
  actionHom_leftUnitor V P :=
    (m.map_inc P (λ_ V.obj).hom).trans (actionHom_leftUnitor V.obj P)
  actionHom_rightUnitor V P :=
    (m.map_inc P (ρ_ V.obj).hom).trans (actionHom_rightUnitor V.obj P)

end RightCentralAction

end FurtherNotions.AnnulusCategory

end
