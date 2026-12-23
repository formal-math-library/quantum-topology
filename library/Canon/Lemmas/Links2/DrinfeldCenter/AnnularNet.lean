import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Published2.DrinfeldCenter.Induction
import Canon.TensorCat.TubeCategory

/-!
# String nets on the annulus act on morphisms to objects of the Drinfeld centre

Let `C` be a pivotal category and `Y` an object of its Drinfeld centre. A string net on the
annulus, cut open along a radius, is a morphism `f : X ⊗ V ⟶ W ⊗ X`, where `X` is the strand
that crosses the radius. It carries a morphism `g : W ⟶ Y` to a morphism `V ⟶ Y`: first `f`,
then `g`, then the strand `X` is moved across `Y` by the half-braiding and closed.

## Main definitions

* `Published2.DrinfeldCenter.closeNet`: the morphism `V ⟶ Y` given by `f` and `g`.
* `Published2.DrinfeldCenter.netAction`: the same for classes of nets, as a bilinear map.
* `Published2.DrinfeldCenter.inducedByNet`: the morphism of the centre between the inductions of `V`
  and `W` that a net from `V` to `W` induces.

## Main results

* `Published2.DrinfeldCenter.closeNet_slide`: sliding a morphism across the radius changes
  nothing.
* `Published2.DrinfeldCenter.netAction_id`, `Published2.DrinfeldCenter.netAction_comp`: the
  annulus of radial strands acts as the identity, and stacked annuli act one after the other.
* `Published2.DrinfeldCenter.inducedByNet_id`, `Published2.DrinfeldCenter.inducedByNet_comp`: so
  the induced morphisms of the centre form a functor.
-/

universe w v u

noncomputable section

namespace Published2.DrinfeldCenter

open CategoryTheory MonoidalCategory DirectSum TensorCat
open TensorCat.DrinfeldCenter (forget halfBraiding)

attribute [local instance] PivotalCategoryB.leftDualPairing

section Close

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The morphism `V ⟶ Y` to an object of the Drinfeld centre given by `f : X ⊗ V ⟶ W ⊗ X` and
`g : W ⟶ Y`: the partial trace over `X` of `f`, followed by `g`, followed by the half-braiding
`Y ⊗ X ≅ X ⊗ Y`. -/
def closeNet (Y : DrinfeldCenter C) {V W X : C} (f : X ⊗ V ⟶ W ⊗ X)
    (g : W ⟶ (forget C).obj Y) : V ⟶ (forget C).obj Y :=
  Pivotal.leftPartialTrace X (Xᘁ : C) (f ≫ g ▷ X ≫ (halfBraiding Y X).hom)

/-- Sliding a morphism `φ` of the strand across the radius changes nothing. -/
theorem closeNet_slide (Y : DrinfeldCenter C) {V W X X' : C} (φ : X ⟶ X')
    (f : X' ⊗ V ⟶ W ⊗ X) (g : W ⟶ (forget C).obj Y) :
    closeNet Y (φ ▷ V ≫ f) g = closeNet Y (f ≫ W ◁ φ) g := by
  dsimp only [closeNet]
  rw [Category.assoc, Pivotal.leftPartialTrace_cyclic X (Xᘁ : C) X' (X'ᘁ : C) φ
    (PivotalCategoryB.matesAgree φ)]
  congr 1
  simp only [Category.assoc]
  rw [← DrinfeldCenter.halfBraiding_naturality, whisker_exchange_assoc]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The half-braiding of an object of the centre at the unit object is the unit constraint. -/
theorem halfBraiding_tensorUnit (Y : DrinfeldCenter C) :
    (halfBraiding Y (𝟙_ C)).hom = (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [← cancel_mono (λ_ ((forget C).obj Y)).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (forget C).map (braiding_leftUnitor Y)

/-- A net without a strand across the radius acts by composition. -/
theorem closeNet_unit (Y : DrinfeldCenter C) {V : C} (g : V ⟶ (forget C).obj Y) :
    closeNet Y ((λ_ V).hom ≫ (ρ_ V).inv) g = g := by
  have h : ((λ_ V).hom ≫ (ρ_ V).inv) ≫ g ▷ 𝟙_ C ≫ (ρ_ ((forget C).obj Y)).hom ≫
      (λ_ ((forget C).obj Y)).inv = 𝟙_ C ◁ g ≫ 𝟙 _ := by
    rw [rightUnitor_naturality_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id]
    rw [leftUnitor_inv_naturality, Iso.hom_inv_id_assoc]
  dsimp only [closeNet]
  rw [halfBraiding_tensorUnit, h, Pivotal.leftPartialTrace_comp_left, Pivotal.leftPartialTrace_id,
    ← PivotalCategoryB.leftTrace_eq]
  change g ≫ _ ≫ PivotalCategoryB.dim (𝟙_ C) ▷ _ ≫ _ = g
  rw [PivotalCategoryB.dim_unit, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
    Category.comp_id]

/-- A morphism before the net comes before the result. -/
theorem closeNet_whiskerLeft_comp (Y : DrinfeldCenter C) {U V W X : C} (a : U ⟶ V)
    (f : X ⊗ V ⟶ W ⊗ X) (g : W ⟶ (forget C).obj Y) :
    closeNet Y (X ◁ a ≫ f) g = a ≫ closeNet Y f g := by
  dsimp only [closeNet]
  rw [Category.assoc, Pivotal.leftPartialTrace_comp_left]

/-- The loop of colour `X` acts on the identity of the unit object as the dimension of `X`. -/
theorem closeNet_loop (X : C) :
    closeNet (𝟙_ (DrinfeldCenter C)) ((ρ_ X).hom ≫ (λ_ X).inv) (𝟙 (𝟙_ C)) =
      PivotalCategoryB.dim X := by
  have h : ((ρ_ X).hom ≫ (λ_ X).inv) ≫ 𝟙 (𝟙_ C) ▷ X ≫
      (halfBraiding (𝟙_ (DrinfeldCenter C)) X).hom = 𝟙 (X ⊗ 𝟙_ C) := by
    change ((ρ_ X).hom ≫ (λ_ X).inv) ≫ 𝟙 (𝟙_ C) ▷ X ≫ ((λ_ X).hom ≫ (ρ_ X).inv) = 𝟙 (X ⊗ 𝟙_ C)
    simp
  dsimp only [closeNet]
  refine (congrArg _ h).trans ((Pivotal.leftPartialTrace_id X (Xᘁ : C) (𝟙_ C)).trans ?_)
  rw [← PivotalCategoryB.leftTrace_eq]
  change _ ≫ PivotalCategoryB.dim X ▷ 𝟙_ C ≫ _ = _
  rw [unitors_equal, rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]

/-- Stacked nets act one after the other. -/
theorem closeNet_stack (Z : DrinfeldCenter C) {U V W X Y : C} (f : X ⊗ U ⟶ V ⊗ X)
    (g : Y ⊗ V ⟶ W ⊗ Y) (h : W ⟶ (forget C).obj Z) :
    closeNet Z ((α_ Y X U).hom ≫ Y ◁ f ≫ (α_ Y V X).inv ≫ g ▷ X ≫ (α_ W Y X).hom) h =
      closeNet Z f (closeNet Z g h) := by
  have key : (α_ Y X U).inv ≫ (((α_ Y X U).hom ≫ Y ◁ f ≫ (α_ Y V X).inv ≫ g ▷ X ≫
      (α_ W Y X).hom) ≫ h ▷ (Y ⊗ X) ≫ (halfBraiding Z (Y ⊗ X)).hom) ≫ (α_ Y X _).hom =
      Y ◁ f ≫ ((α_ Y V X).inv ≫ (g ≫ h ▷ Y ≫ (halfBraiding Z Y).hom) ▷ X ≫ (α_ Y _ X).hom) ≫
        Y ◁ (halfBraiding Z X).hom := by
    rw [DrinfeldCenter.halfBraiding_tensor]
    simp
  dsimp only [closeNet]
  rw [← @Pivotal.leftPartialTrace_eq_of_matesAgree C _ _ (Y ⊗ X) ((Xᘁ : C) ⊗ (Yᘁ : C)) _ _ _ _ _
    (PivotalCategoryB.matesAgree_id_tensor_rightDual Y X), Pivotal.leftPartialTrace_tensor, key,
    Pivotal.leftPartialTrace_comp_left, Pivotal.leftPartialTrace_comp_right,
    Pivotal.leftPartialTrace_whiskerRight]

/-- The action of a net is natural in the object of the centre. -/
theorem closeNet_comp_map {Y Z : DrinfeldCenter C} {V W X : C} (f : X ⊗ V ⟶ W ⊗ X)
    (g : W ⟶ (forget C).obj Y) (t : Y ⟶ Z) :
    closeNet Y f g ≫ (forget C).map t = closeNet Z f (g ≫ (forget C).map t) := by
  dsimp only [closeNet]
  rw [← Pivotal.leftPartialTrace_comp_right, Category.assoc, Category.assoc, comp_whiskerRight,
    Category.assoc, ← DrinfeldCenter.halfBraiding_comm]

end Close

section Linear

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The morphism `closeNet Y f g` is bilinear in `f` and `g`. -/
def closeNetLinear (Y : DrinfeldCenter C) (V W X : C) :
    (X ⊗ V ⟶ W ⊗ X) →ₗ[k] (W ⟶ (forget C).obj Y) →ₗ[k] (V ⟶ (forget C).obj Y) :=
  LinearMap.mk₂ k (closeNet Y)
    (by
      intro f f' g
      simp [closeNet, Pivotal.leftPartialTrace, MonoidalPreadditive.whiskerLeft_add])
    (by intro c f g; simp [closeNet, Pivotal.leftPartialTrace, MonoidalLinear.whiskerLeft_smul])
    (by
      intro f g g'
      simp [closeNet, Pivotal.leftPartialTrace, MonoidalPreadditive.whiskerLeft_add,
        MonoidalPreadditive.add_whiskerRight])
    (by
      intro c f g
      simp [closeNet, Pivotal.leftPartialTrace, MonoidalLinear.whiskerLeft_smul,
        MonoidalLinear.smul_whiskerRight])

open scoped Classical in
/-- The action of the string nets on the annulus from `V` to `W` on the morphisms to an object `Y`
of the Drinfeld centre, as a bilinear map: the class of a cut net `f` carries `g : W ⟶ Y` to
`closeNet Y f g : V ⟶ Y`. -/
def netAction (Y : DrinfeldCenter C) (V W : C) :
    Tube.Hom k V W →ₗ[k] (W ⟶ (forget C).obj Y) →ₗ[k] (V ⟶ (forget C).obj Y) :=
  (Tube.slide k V W).liftQ (toModule k C _ fun X => closeNetLinear k Y V W X) (by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨X, X', φ, f, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, toModule_lof, toModule_lof, sub_eq_zero]
    exact LinearMap.ext fun g => closeNet_slide Y φ f g)

@[simp]
theorem netAction_mk (Y : DrinfeldCenter C) {V W : C} (X : C) (f : X ⊗ V ⟶ W ⊗ X)
    (g : W ⟶ (forget C).obj Y) : netAction k Y V W (Tube.mk k X f) g = closeNet Y f g := by
  classical
  change toModule k C _ (fun X => closeNetLinear k Y V W X) (lof k C _ X f) g = _
  rw [toModule_lof]
  rfl

/-- The annulus of radial strands acts as the identity. -/
theorem netAction_id (Y : DrinfeldCenter C) {V : C} (g : V ⟶ (forget C).obj Y) :
    netAction k Y V V (Tube.id k V) g = g := by
  rw [Tube.id, netAction_mk, closeNet_unit]

/-- Stacked annuli act one after the other. -/
theorem netAction_comp (Z : DrinfeldCenter C) {U V W : C} (a : Tube.Hom k U V)
    (b : Tube.Hom k V W) (h : W ⟶ (forget C).obj Z) :
    netAction k Z U W (Tube.comp k U V W a b) h =
      netAction k Z U V a (netAction k Z V W b h) := by
  induction a using Tube.Hom.induction_on with
  | zero => simp
  | mk X f =>
    induction b using Tube.Hom.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | mk Y g => rw [Tube.comp_mk_mk, netAction_mk, netAction_mk, netAction_mk, closeNet_stack]
    | add b b' hb hb' => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        map_add, hb, hb']
  | add a a' ha ha' => rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply, ha, ha']

/-- The action of the nets is natural in the object of the centre. -/
theorem netAction_comp_map {Y Z : DrinfeldCenter C} {V W : C} (a : Tube.Hom k V W)
    (g : W ⟶ (forget C).obj Y) (t : Y ⟶ Z) :
    netAction k Y V W a g ≫ (forget C).map t = netAction k Z V W a (g ≫ (forget C).map t) := by
  induction a using Tube.Hom.induction_on with
  | zero => simp
  | mk X f => rw [netAction_mk, netAction_mk, closeNet_comp_map]
  | add a a' ha ha' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Preadditive.add_comp, ha, ha']

variable [(forget C).IsRightAdjoint]

/-- The morphism of the Drinfeld centre from the induction of `V` to the induction of `W` that a
string net on the annulus from `V` to `W` induces: its composite with the unit `V ⟶ I(V)` is the
result of the action of the net on the unit `W ⟶ I(W)`. -/
def inducedByNet {V W : C} (a : Tube.Hom k V W) : (induction C).obj V ⟶ (induction C).obj W :=
  (inductionHomEquiv k V ((induction C).obj W)).symm
    (netAction k ((induction C).obj W) V W a ((inductionUnit C).app W))

/-- The morphism induced by a net is determined by its composite with the unit. -/
theorem unit_comp_inducedByNet {V W : C} (a : Tube.Hom k V W) :
    (inductionUnit C).app V ≫ (forget C).map (inducedByNet k a) =
      netAction k ((induction C).obj W) V W a ((inductionUnit C).app W) :=
  (inductionHomEquiv k V ((induction C).obj W)).apply_symm_apply _

/-- The annulus of radial strands induces the identity. -/
theorem inducedByNet_id (V : C) : inducedByNet k (Tube.id k V) = 𝟙 ((induction C).obj V) :=
  (inductionHomEquiv k V ((induction C).obj V)).injective (by
    refine (unit_comp_inducedByNet k _).trans ((netAction_id k _ _).trans ?_)
    exact ((congrArg (_ ≫ ·) ((forget C).map_id _)).trans (Category.comp_id _)).symm)

/-- Stacked annuli induce the composite morphism. -/
theorem inducedByNet_comp {U V W : C} (a : Tube.Hom k U V) (b : Tube.Hom k V W) :
    inducedByNet k (Tube.comp k U V W a b) = inducedByNet k a ≫ inducedByNet k b :=
  (inductionHomEquiv k U ((induction C).obj W)).injective (by
    refine (unit_comp_inducedByNet k _).trans ((netAction_comp k _ a b _).trans ?_)
    rw [← unit_comp_inducedByNet, ← netAction_comp_map, ← unit_comp_inducedByNet]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((forget C).map_comp _ _).symm))

/-- A morphism of `C` drawn along a radius induces its induction. -/
theorem inducedByNet_radial {V W : C} (f : V ⟶ W) :
    inducedByNet k (Tube.mk k (𝟙_ C) ((λ_ V).hom ≫ f ≫ (ρ_ W).inv)) = (induction C).map f :=
  (inductionHomEquiv k V ((induction C).obj W)).injective (by
    refine (unit_comp_inducedByNet k _).trans ?_
    rw [netAction_mk, ← leftUnitor_naturality_assoc, closeNet_whiskerLeft_comp, closeNet_unit]
    exact (inductionUnit C).naturality f)

/-- The loop of colour `X` around the annulus acts on the morphism from the induction of the unit
object to the unit object of the centre as the dimension of `X`. -/
theorem unit_comp_inducedByNet_loop (X : C) :
    (inductionUnit C).app (𝟙_ C) ≫ (forget C).map
      (inducedByNet k (Tube.mk k X ((ρ_ X).hom ≫ (λ_ X).inv)) ≫
        (inductionHomEquiv k (𝟙_ C) (𝟙_ (DrinfeldCenter C))).symm (𝟙 (𝟙_ C))) =
      PivotalCategoryB.dim X := by
  rw [Functor.map_comp]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (forget C).map _)
    (unit_comp_inducedByNet k _))).trans ((netAction_comp_map k _ _ _).trans ?_)
  exact (congrArg _ ((inductionHomEquiv k (𝟙_ C) (𝟙_ (DrinfeldCenter C))).apply_symm_apply
    _)).trans ((netAction_mk k _ _ _ _).trans (closeNet_loop X))

end Linear

end Published2.DrinfeldCenter
