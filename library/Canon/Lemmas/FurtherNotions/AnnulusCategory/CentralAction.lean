/-
Actions of the free modules over a central commutative algebra.
-/
import Canon.Lemmas.TensorCat.CentralMod.Monoidal
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Module categories over the free modules of a central algebra

Let `L` be a commutative algebra of the Drinfeld centre of `C`, with underlying algebra `L₀`.  The
free `L₀`-modules form a monoidal category.  A module category `M` over `C` becomes one over the
free modules when `L₀` acts on every object of `M`, naturally and in such a way that the action on
`Z ⊙ₗ P` is the one on `P` past `Z`, by the half-braiding of `L`.

## Main definitions

* `FurtherNotions.AnnulusCategory.unitMap L`: the map of the free module on `L₀` to the unit.
* `FurtherNotions.AnnulusCategory.CentralAction L M`: actions of `L₀` on the objects of `M`.
* `FurtherNotions.AnnulusCategory.CentralAction.action`: the action of the free modules.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open TensorCat TensorCat.DrinfeldCenter TensorCat.CentralMod
open scoped CategoryTheory.Obj

universe v v' u u'

noncomputable section

namespace FurtherNotions.AnnulusCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (L : DrinfeldCenter C) [MonObj L]

/-- The map from the free module on the algebra to the unit that is the identity of the algebra. -/
def unitMap : (FreeMod.of ((forget C).obj L) : FreeMod ((forget C).obj L)) ⟶ 𝟙_ _ :=
  ⟨(λ_ ((forget C).obj L)).inv⟩

/-- The algebra is the object of internal endomorphisms of the unit of its free modules: maps into
it are the maps of free modules to the unit. -/
theorem bijective_inc_comp_unitMap (X : C) : Function.Bijective fun f : X ⟶ (forget C).obj L =>
    (FreeMod.inc f : FreeMod.of X ⟶ FreeMod.of ((forget C).obj L)) ≫ unitMap L := by
  have h : ∀ f : X ⟶ (forget C).obj L, ((FreeMod.inc f : FreeMod.of X ⟶
      FreeMod.of ((forget C).obj L)) ≫ unitMap L).hom = f ≫ (λ_ ((forget C).obj L)).inv :=
    fun f => FreeMod.inc_comp_hom f (unitMap L)
  refine ⟨fun f g hfg => ?_, fun g => ⟨g.hom ≫ (λ_ ((forget C).obj L)).hom, FreeMod.hom_ext ?_⟩⟩
  · have h₂ := congrArg FreeMod.Hom.hom hfg
    exact (cancel_mono (λ_ ((forget C).obj L)).inv).1 ((h f).symm.trans (h₂.trans (h g)))
  · refine (h _).trans ?_
    rw [Category.assoc, Iso.hom_inv_id]
    exact Category.comp_id _

/-- An action of the algebra `L` of the Drinfeld centre on every object of the left module category
`M`, natural and compatible with the half-braiding. -/
structure CentralAction (M : Type u') [Category.{v'} M] [MonoidalLeftAction C M] where
  /-- The action on `P`. -/
  act (P : M) : (forget C).obj L ⊙ₗ P ⟶ P
  /-- The actions are natural. -/
  naturality {P Q : M} (g : P ⟶ Q) : (forget C).obj L ⊴ₗ g ≫ act Q = act P ≫ g
  /-- The unit of the algebra acts trivially. -/
  one (P : M) : η[(forget C).obj L] ⊵ₗ P ≫ act P = (λₗ P).hom
  /-- A product acts by one factor after the other. -/
  mul (P : M) : μ[(forget C).obj L] ⊵ₗ P ≫ act P =
    (αₗ _ _ P).hom ≫ (forget C).obj L ⊴ₗ act P ≫ act P
  /-- The action on `Z ⊙ₗ P` is the one on `P`, past `Z`. -/
  halfBraiding (Z : C) (P : M) : (αₗ _ Z P).hom ≫ act (Z ⊙ₗ P) =
    (halfBraiding L Z).hom ⊵ₗ P ≫ (αₗ Z _ P).hom ≫ Z ⊴ₗ act P

namespace CentralAction

variable {L} {M : Type u'} [Category.{v'} M] [MonoidalLeftAction C M] (m : CentralAction L M)

/-- How a map of free modules acts on an object: as the map `V ⟶ W ⊗ L₀`, followed by the action of
the algebra. -/
def map {V W : FreeMod ((forget C).obj L)} (f : V ⟶ W) (P : M) : V.obj ⊙ₗ P ⟶ W.obj ⊙ₗ P :=
  f.hom ⊵ₗ P ≫ (αₗ W.obj _ P).hom ≫ W.obj ⊴ₗ m.act P

/-- The map of free modules given by a morphism acts as the morphism. -/
theorem map_inc {V W : C} (f : V ⟶ W) (P : M) :
    m.map (FreeMod.inc f : FreeMod.of V ⟶ FreeMod.of W) P = f ⊵ₗ P := by
  have h : FreeMod.unit ((forget C).obj L) W ⊵ₗ P ≫ (αₗ W _ P).hom ≫ W ⊴ₗ m.act P = 𝟙 _ := by
    rw [FreeMod.unit, comp_actionHomLeft, whiskerLeft_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← actionHomRight_comp, m.one, ← rightUnitor_actionHom, ← comp_actionHomLeft,
      Iso.inv_hom_id, id_actionHomLeft]
  rw [map, FreeMod.inc_hom, comp_actionHomLeft, Category.assoc, h, Category.comp_id]

/-- The map from the free module on the algebra to the unit acts by the action of the algebra. -/
theorem map_unitMap (P : M) : m.map (unitMap L) P ≫ (λₗ P).hom = m.act P := by
  change ((λ_ ((forget C).obj L)).inv ⊵ₗ P ≫ (αₗ (𝟙_ C) _ P).hom ≫ 𝟙_ C ⊴ₗ m.act P) ≫ _ = _
  rw [Category.assoc, Category.assoc, ← actionUnitIso_hom_naturality,
    ← leftUnitor_actionHom_assoc, inv_hom_actionHomLeft_assoc]

/-- Multiplying in the free module and then acting is acting twice. -/
theorem act_actionHomLeft (U : C) (P : M) :
    FreeMod.act ((forget C).obj L) U ⊵ₗ P ≫ (αₗ U _ P).hom ≫ U ⊴ₗ m.act P =
      (αₗ (U ⊗ _) _ P).hom ≫ (U ⊗ (forget C).obj L) ⊴ₗ m.act P ≫ (αₗ U _ P).hom ≫
        U ⊴ₗ m.act P := by
  rw [FreeMod.act, comp_actionHomLeft, whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensor_actionHomRight]
  rw [← actionHomRight_comp, m.mul]
  simp only [actionHomRight_comp]
  rw [associator_actionHom_assoc]

/-- A composite acts as the composite. -/
theorem map_comp {V W U : FreeMod ((forget C).obj L)} (f : V ⟶ W) (g : W ⟶ U) (P : M) :
    m.map (f ≫ g) P = m.map f P ≫ m.map g P := by
  have h : (g.hom ▷ (forget C).obj L) ⊵ₗ P ≫ (αₗ (U.obj ⊗ _) _ P).hom =
      (αₗ W.obj _ P).hom ≫ g.hom ⊵ₗ ((forget C).obj L ⊙ₗ P) := by
    rw [whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [map, FreeMod.comp_hom, comp_actionHomLeft, Category.assoc]
  rw [m.act_actionHomLeft, reassoc_of% h, ← action_exchange_assoc]

/-- The maps of free modules act naturally. -/
theorem map_naturality {V W : FreeMod ((forget C).obj L)} (f : V ⟶ W) {P Q : M} (g : P ⟶ Q) :
    V.obj ⊴ₗ g ≫ m.map f Q = m.map f P ≫ W.obj ⊴ₗ g := by
  simp only [map, Category.assoc, ← actionHomRight_comp, ← m.naturality]
  rw [action_exchange_assoc, tensor_actionHomRight_assoc, actionHomRight_comp, Iso.inv_hom_id_assoc]

omit [MonObj L] in
/-- The inverse associator acts by the associators of the action. -/
theorem associator_inv_actionHomLeft (W U : C) (P : M) :
    (α_ W U ((forget C).obj L)).inv ⊵ₗ P ≫ (αₗ (W ⊗ U) _ P).hom =
      (αₗ W (U ⊗ _) P).hom ≫ W ⊴ₗ (αₗ U _ P).hom ≫ (αₗ W U (_ ⊙ₗ P)).inv := by
  rw [← cancel_epi ((α_ W U ((forget C).obj L)).hom ⊵ₗ P), hom_inv_actionHomLeft_assoc,
    associator_actionHom_assoc, Iso.hom_inv_id, Category.comp_id]

/-- A map of free modules whiskered on the left acts beside. -/
theorem map_whiskerLeft (U : FreeMod ((forget C).obj L)) {V W : FreeMod ((forget C).obj L)}
    (f : V ⟶ W) (P : M) : m.map (U ◁ f) P =
      (αₗ U.obj V.obj P).hom ≫ U.obj ⊴ₗ m.map f P ≫ (αₗ U.obj W.obj P).inv := by
  rw [map, whiskerLeft_hom, comp_actionHomLeft, whiskerLeft_actionHomLeft]
  simp only [Category.assoc, tensorObj_obj]
  rw [reassoc_of% associator_inv_actionHomLeft U.obj W.obj P]
  simp only [map, tensor_actionHomRight, actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- Moving the algebra past `U` and then acting is acting on the object on which `U` has acted. -/
theorem slide_actionHomLeft (W U : C) (P : M) :
    slide L W U ⊵ₗ P ≫ (αₗ (W ⊗ U) _ P).hom ≫ (W ⊗ U) ⊴ₗ m.act P =
      (αₗ (W ⊗ _) U P).hom ≫ (αₗ W _ (U ⊙ₗ P)).hom ≫ W ⊴ₗ m.act (U ⊙ₗ P) ≫
        (αₗ W U P).inv := by
  rw [slide, comp_actionHomLeft, comp_actionHomLeft, whiskerLeft_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% associator_inv_actionHomLeft W U P]
  simp only [tensor_actionHomRight, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc, Category.assoc, ← m.halfBraiding,
    actionHomRight_comp_assoc, associator_actionHom_assoc]

/-- A map of free modules whiskered on the right acts on the object on which the other factor has
acted. -/
theorem map_whiskerRight {V W : FreeMod ((forget C).obj L)} (f : V ⟶ W)
    (U : FreeMod ((forget C).obj L)) (P : M) : m.map (f ▷ U) P =
      (αₗ V.obj U.obj P).hom ≫ m.map f (U.obj ⊙ₗ P) ≫ (αₗ W.obj U.obj P).inv := by
  rw [map, whiskerRight_hom, comp_actionHomLeft, whiskerRight_actionHomLeft]
  simp only [Category.assoc, tensorObj_obj]
  rw [m.slide_actionHomLeft]
  simp only [map, Category.assoc, Iso.inv_hom_id_assoc]

/-- The free modules over `L` act on the module category: the free module on `V` as `V`, and a
map by the action of the algebra. -/
@[instance_reducible]
def action [IsCommMonObj L] : MonoidalLeftAction (FreeMod ((forget C).obj L)) M where
  actionObj V P := V.obj ⊙ₗ P
  actionHomLeft f P := m.map f P
  actionHomRight V _ _ g := V.obj ⊴ₗ g
  actionAssocIso V W P := αₗ V.obj W.obj P
  actionUnitIso P := λₗ P
  actionHom_def _ _ := rfl
  actionHomRight_id V P := actionHomRight_id V.obj P
  id_actionHomLeft V P := by
    rw [← FreeMod.inc_id]
    exact (m.map_inc _ _).trans (id_actionHomLeft _ _)
  actionHom_comp f₁ f₂ g₁ g₂ := by
    change m.map (f₁ ≫ f₂) _ ≫ _ ⊴ₗ (g₁ ≫ g₂) = (m.map f₁ _ ≫ _ ⊴ₗ g₁) ≫ m.map f₂ _ ≫ _ ⊴ₗ g₂
    rw [map_comp, actionHomRight_comp, Category.assoc, Category.assoc,
      reassoc_of% m.map_naturality f₂ g₁]
  actionAssocIso_hom_naturality {V V' W W' P Q} f g h := by
    change (m.map (f ▷ W ≫ V' ◁ g) P ≫ (V'.obj ⊗ W'.obj) ⊴ₗ h) ≫ (αₗ V'.obj W'.obj Q).hom =
      (αₗ V.obj W.obj P).hom ≫ m.map f (W.obj ⊙ₗ P) ≫ V'.obj ⊴ₗ (m.map g P ≫ W'.obj ⊴ₗ h)
    rw [map_comp, map_whiskerRight, map_whiskerLeft]
    simp only [tensor_actionHomRight, actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  actionUnitIso_hom_naturality f := actionUnitIso_hom_naturality f
  whiskerLeft_actionHomLeft U _ _ f P := m.map_whiskerLeft U f P
  whiskerRight_actionHomLeft U f P := m.map_whiskerRight f U P
  associator_actionHom U V W P :=
    (congrArg (· ≫ _) (m.map_inc (α_ U.obj V.obj W.obj).hom P)).trans
      (associator_actionHom U.obj V.obj W.obj P)
  leftUnitor_actionHom V P :=
    (m.map_inc (λ_ V.obj).hom P).trans (leftUnitor_actionHom V.obj P)
  rightUnitor_actionHom V P :=
    (m.map_inc (ρ_ V.obj).hom P).trans (rightUnitor_actionHom V.obj P)

end CentralAction

end FurtherNotions.AnnulusCategory

end
