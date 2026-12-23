/-
The module category given by the Drinfeld cocentre over the Drinfeld centre is unique.
-/
import Canon.HigherFusion.GappedBoundary.CocentreModule
import Canon.Lemmas.FieldTheoryResults.TVRT.CocentreAction
import Canon.Lemmas.TensorCat.DoubleDualChange
import Canon.Lemmas.TensorCat.Dual.LinearOverComp
import Canon.Lemmas.TensorCat.Dual.LinearOverNatIso
import Canon.Lemmas.TensorCat.Functor

/-!
# Uniqueness of the cocentre module

Let a braided category `B` act on `A` as the Drinfeld centre of a fusion category `Φ` acts on its
cocentre. Then `B` and `A` with the action are determined by `Φ` up to equivalence.

* `FurtherNotions.leftLinearOverOfComp`: a functor commutes with actions when it does so after a fully
  faithful functor that commutes with them.
* `FurtherNotions.changeDualsLinear`: the action of the centre on the cocentre does not depend on the
  choice of right duals.
* `FurtherNotions.exists_equivalence_of_isCocentreModule`: the uniqueness.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat HigherFusion
open CategoryTheory.RightRigidCategory
open FieldTheoryResults.TVRT
open TensorCat.DrinfeldCocenter (ofRigid forget halfBraiding)

open scoped MonoidalLeftAction

noncomputable section

namespace FurtherNotions

section OfComp

open Functor.OplaxMonoidal

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆

variable {X₁ : Type u₁} [Category.{v₁} X₁] [MonoidalCategory X₁]
  {X₂ : Type u₂} [Category.{v₂} X₂] [MonoidalCategory X₂]
  {X₃ : Type u₃} [Category.{v₃} X₃] [MonoidalCategory X₃]
  {Y₁ : Type u₄} [Category.{v₄} Y₁] {Y₂ : Type u₅} [Category.{v₅} Y₂]
  {Y₃ : Type u₆} [Category.{v₆} Y₃] [MonoidalLeftAction X₁ Y₁] [MonoidalLeftAction X₂ Y₂]
  [MonoidalLeftAction X₃ Y₃]

variable {U₂ : X₂ ⥤ X₃} [U₂.Monoidal] {V₂ : Y₂ ⥤ Y₃}

/-- The inverse comparison is natural in the object that acts. -/
theorem inv_naturality_left (l : LeftLinearOver U₂ V₂) {x x' : X₂} (f : x ⟶ x') (y : Y₂) :
    (l.iso x y).inv ≫ V₂.map (f ⊵ₗ y) = U₂.map f ⊵ₗ V₂.obj y ≫ (l.iso x' y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← l.naturality_left, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The inverse comparison is natural in the object that is acted on. -/
theorem inv_naturality_right (l : LeftLinearOver U₂ V₂) (x : X₂) {y y' : Y₂} (g : y ⟶ y') :
    (l.iso x y).inv ≫ V₂.map (x ⊴ₗ g) = U₂.obj x ⊴ₗ V₂.map g ≫ (l.iso x y').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← l.naturality_right, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The inverse comparison and the associators. -/
theorem inv_associativity (l : LeftLinearOver U₂ V₂) (x x' : X₂) (y : Y₂) :
    (l.iso (x ⊗ x') y).inv ≫ V₂.map (αₗ x x' y).hom =
      δ U₂ x x' ⊵ₗ V₂.obj y ≫ (αₗ (U₂.obj x) (U₂.obj x') (V₂.obj y)).hom ≫
        U₂.obj x ⊴ₗ (l.iso x' y).inv ≫ (l.iso x (x' ⊙ₗ y)).inv := by
  rw [Iso.inv_comp_eq, reassoc_of% (l.associativity x x' y), ← actionHomRight_comp_assoc]
  simp

/-- The inverse comparison and the unitors. -/
theorem inv_unitality (l : LeftLinearOver U₂ V₂) (y : Y₂) :
    (l.iso (𝟙_ X₂) y).inv ≫ V₂.map (λₗ y).hom = η U₂ ⊵ₗ V₂.obj y ≫ (λₗ (V₂.obj y)).hom := by
  rw [Iso.inv_comp_eq, l.unitality]

/-- A functor commutes with the actions through `U₁` when it does so after a fully faithful functor
that commutes with them. -/
def leftLinearOverOfComp {U₁ : X₁ ⥤ X₂} [U₁.Monoidal] {V₁ : Y₁ ⥤ Y₂} [V₂.Full] [V₂.Faithful]
    (l : LeftLinearOver (U₁ ⋙ U₂) (V₁ ⋙ V₂)) (l₂ : LeftLinearOver U₂ V₂) :
    LeftLinearOver U₁ V₁ where
  iso x y := V₂.preimageIso (l.iso x y ≪≫ (l₂.iso (U₁.obj x) (V₁.obj y)).symm)
  naturality_left {x x'} f y := V₂.map_injective (by
    have h : V₂.map (V₁.map (f ⊵ₗ y)) ≫ (l.iso x' y).hom = _ := l.naturality_left f y
    simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
      Iso.symm_hom, Category.assoc]
    rw [reassoc_of% h, inv_naturality_left])
  naturality_right x y y' g := V₂.map_injective (by
    have h : V₂.map (V₁.map (x ⊴ₗ g)) ≫ (l.iso x y').hom = _ := l.naturality_right x g
    simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
      Iso.symm_hom, Category.assoc]
    rw [reassoc_of% h, inv_naturality_right])
  associativity x x' y := V₂.map_injective (by
    have h := l.associativity x x' y
    simp only [comp_δ, Functor.comp_obj, Functor.comp_map, comp_actionHomLeft, Category.assoc] at h
    simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
      Iso.symm_hom, Category.assoc]
    rw [reassoc_of% (inv_naturality_left l₂ (δ U₁ x x') (V₁.obj y)), inv_associativity,
      inv_naturality_right]
    simp only [Functor.map_preimage, actionHomRight_comp, Category.assoc]
    rw [reassoc_of% h])
  unitality y := V₂.map_injective (by
    have h := l.unitality y
    simp only [comp_η, Functor.comp_obj, Functor.comp_map, comp_actionHomLeft, Category.assoc] at h
    simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
      Iso.symm_hom, Category.assoc]
    rw [reassoc_of% (inv_naturality_left l₂ (η U₁) (V₁.obj y)), inv_unitality, h])

end OfComp

section Cocentre

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The twisted half-braiding for the right duals `r₂` that one for the right duals `r₁` gives. -/
def changeBraiding (r₁ r₂ : RightRigidCategory C) (a : @ofRigid C _ _ r₁) (U : C) :
    (@forget C _ _ r₁).obj a ⊗ U ≅ r₂.dual (r₂.dual U) ⊗ (@forget C _ _ r₁).obj a :=
  @halfBraiding C _ _ r₁ a U ≪≫ whiskerRightIso (doubleDualChangeIso r₁ r₂ U) _

theorem changeBraiding_natural (r₁ r₂ : RightRigidCategory C) (a : @ofRigid C _ _ r₁) {U V : C}
    (f : U ⟶ V) :
    (@forget C _ _ r₁).obj a ◁ f ≫ (changeBraiding r₁ r₂ a V).hom =
      (changeBraiding r₁ r₂ a U).hom ≫ r₂.doubleDualMap f ▷ (@forget C _ _ r₁).obj a := by
  simp only [changeBraiding, Iso.trans_hom, whiskerRightIso_hom, doubleDualChangeIso_hom]
  rw [@halfBraiding_natural_assoc C _ _ r₁, Category.assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, ← doubleDualChange_naturality]

theorem changeBraiding_mul (r₁ r₂ : RightRigidCategory C) (a : @ofRigid C _ _ r₁) (U V : C) :
    (changeBraiding r₁ r₂ a (U ⊗ V)).hom =
      (α_ _ _ _).inv ≫ (changeBraiding r₁ r₂ a U).hom ▷ V ≫ (α_ _ _ _).hom ≫
        r₂.dual (r₂.dual U) ◁ (changeBraiding r₁ r₂ a V).hom ≫ (α_ _ _ _).inv ≫
          inv (@doubleDualTensorHom C _ _ r₂ U V) ▷ (@forget C _ _ r₁).obj a := by
  simp only [changeBraiding, Iso.trans_hom, whiskerRightIso_hom, doubleDualChangeIso_hom]
  rw [@halfBraiding_mul C _ _ r₁]
  simp only [Category.assoc]
  rw [← comp_whiskerRight, inv_doubleDualTensorHom_comp_doubleDualChange, comp_whiskerRight,
    MonoidalCategory.tensorHom_def]
  have h := whisker_exchange (doubleDualChange r₁ r₂ U) (@halfBraiding C _ _ r₁ a V).hom
  simp only [whiskerRight_tensor, Category.assoc] at h
  simp [reassoc_of% h]

/-- The same morphisms commute with the twisted half-braidings for the two choices. -/
theorem comm_changeBraiding_iff (r₁ r₂ : RightRigidCategory C) {a b : @ofRigid C _ _ r₁}
    (f : (@forget C _ _ r₁).obj a ⟶ (@forget C _ _ r₁).obj b) (U : C) :
    f ▷ U ≫ (changeBraiding r₁ r₂ b U).hom =
        (changeBraiding r₁ r₂ a U).hom ≫ r₂.dual (r₂.dual U) ◁ f ↔
      f ▷ U ≫ (@halfBraiding C _ _ r₁ b U).hom =
        (@halfBraiding C _ _ r₁ a U).hom ≫ r₁.dual (r₁.dual U) ◁ f := by
  simp only [changeBraiding, Iso.trans_hom, Category.assoc, whiskerRightIso_hom]
  rw [← whisker_exchange, ← Category.assoc, ← Category.assoc, cancel_mono]

/-- The functor between the categories of objects with a twisted half-braiding for two choices of
right duals. It keeps the underlying objects and morphisms. -/
def changeDuals (r₁ r₂ : RightRigidCategory C) :
    (@ofRigid C _ _ r₁ : Type max u v) ⥤ (@ofRigid C _ _ r₂ : Type max u v) where
  obj a := @DrinfeldCocenter.mk C _ _ r₂ ((@forget C _ _ r₁).obj a) ⟨changeBraiding r₁ r₂ a,
    fun _ _ => changeBraiding_natural r₁ r₂ a, @twisted_unit_of_tensor C _ _ r₂ _ _
      (changeBraiding_natural r₁ r₂ a) (changeBraiding_mul r₁ r₂ a), changeBraiding_mul r₁ r₂ a⟩
  map f := @cocentreHomMk C _ _ r₂ _ _ ((@forget C _ _ r₁).map f) fun U =>
    (comm_changeBraiding_iff r₁ r₂ _ U).mpr (@cocentre_comm C _ _ r₁ _ _ f U)

theorem isEquivalence_changeDuals (r₁ r₂ : RightRigidCategory C) :
    (changeDuals r₁ r₂).IsEquivalence where
  faithful := ⟨fun h => @cocentre_hom_ext C _ _ r₁ _ _ _ _ (congrArg (@forget C _ _ r₂).map h)⟩
  full := ⟨fun g => ⟨@cocentreHomMk C _ _ r₁ _ _ ((@forget C _ _ r₂).map g) fun U =>
    (comm_changeBraiding_iff r₁ r₂ _ U).mp (@cocentre_comm C _ _ r₂ _ _ g U), rfl⟩⟩
  essSurj := ⟨fun b => ⟨(changeDuals r₂ r₁).obj b, ⟨@cocentreIsoMk C _ _ r₂ _ _ (Iso.refl _)
    fun U => by
      change 𝟙 _ ▷ U ≫ (@halfBraiding C _ _ r₂ b U).hom = (((@halfBraiding C _ _ r₂ b U).hom ≫
        doubleDualChange r₂ r₁ U ▷ _) ≫ doubleDualChange r₁ r₂ U ▷ _) ≫ _ ◁ 𝟙 _
      simp only [Category.assoc]
      rw [← comp_whiskerRight_assoc, doubleDualChange_comp, doubleDualChange_self]
      simp⟩⟩⟩

/-- A change of the right duals commutes with the action of the centre. -/
def changeDualsLinear (r₁ r₂ : RightRigidCategory C) :
    letI := @centreAction C _ _ r₁
    letI := @centreAction C _ _ r₂
    LeftLinearOver (𝟭 (DrinfeldCenter C)) (changeDuals r₁ r₂) :=
  letI := @centreAction C _ _ r₁
  letI := @centreAction C _ _ r₂
  { iso := fun b a => @cocentreIsoMk C _ _ r₂ _ _ (Iso.refl _) fun U => by
      let X := (@DrinfeldCocenter.forget C _ _ r₁).obj a
      let Y := (DrinfeldCenter.forget C).obj b
      have h := DrinfeldCenter.halfBraiding_naturality b
        (RightRigidCategory.doubleDualChange r₁ r₂ U)
      change 𝟙 (Y ⊗ X) ▷ U ≫ (α_ Y X U).hom ≫
          Y ◁ ((@DrinfeldCocenter.halfBraiding C _ _ r₁ a U).hom ≫
            RightRigidCategory.doubleDualChange r₁ r₂ U ▷ X) ≫ (α_ _ _ _).inv ≫
          (DrinfeldCenter.halfBraiding b (r₂.dual (r₂.dual U))).hom ▷ X ≫ (α_ _ _ _).hom =
        (((α_ Y X U).hom ≫ Y ◁ (@DrinfeldCocenter.halfBraiding C _ _ r₁ a U).hom ≫ (α_ _ _ _).inv ≫
          (DrinfeldCenter.halfBraiding b (r₁.dual (r₁.dual U))).hom ▷ X ≫ (α_ _ _ _).hom) ≫
            RightRigidCategory.doubleDualChange r₁ r₂ U ▷ (Y ⊗ X)) ≫
          r₂.dual (r₂.dual U) ◁ 𝟙 (Y ⊗ X)
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
        ← comp_whiskerRight_assoc, h]
      simp
      rfl
    naturality_left := fun f a => @cocentre_hom_ext C _ _ r₂ _ _ _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    naturality_right := fun b _ _ g => @cocentre_hom_ext C _ _ r₂ _ _ _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    associativity := fun b b' a => @cocentre_hom_ext C _ _ r₂ _ _ _ _ (by
      let X := (@DrinfeldCocenter.forget C _ _ r₁).obj a
      let Y := (DrinfeldCenter.forget C).obj b
      let Z := (DrinfeldCenter.forget C).obj b'
      change 𝟙 ((Y ⊗ Z) ⊗ X) ≫ 𝟙 (Y ⊗ Z) ▷ X ≫ (α_ Y Z X).hom =
        (α_ Y Z X).hom ≫ 𝟙 (Y ⊗ Z ⊗ X) ≫ Y ◁ 𝟙 (Z ⊗ X)
      simp)
    unitality := fun a => @cocentre_hom_ext C _ _ r₂ _ _ _ _ (by
      let X := (@DrinfeldCocenter.forget C _ _ r₁).obj a
      change 𝟙 (𝟙_ C ⊗ X) ≫ 𝟙 (𝟙_ C) ▷ X ≫ (λ_ X).hom = (λ_ X).hom
      simp) }

end Cocentre

variable {B B' : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [Category.{0} B'] [Preadditive B'] [Linear ℂ B'] [MonoidalCategory B']
  [BraidedCategory B'] {A A' : Type 1} [Category.{0} A] [Preadditive A] [Linear ℂ A]
  {m : MonoidalLeftAction B A} [Category.{0} A'] [Preadditive A'] [Linear ℂ A']
  {m' : MonoidalLeftAction B' A'} {Φ : FinTensorCat.{0, 0, 1} ℂ}

attribute [local instance] centreAction in
/-- An action like that on the cocentre is carried to that on the cocentre by equivalences. -/
theorem exists_leftLinearOver_of_isCocentreModule (h : IsCocentreModule B A Φ m) :
    ∃ (_ : RightRigidCategory Φ.carrier) (e : A ≌ (DrinfeldCocenter.ofRigid Φ.carrier : Type 1))
      (G : B ⥤ DrinfeldCenter Φ.carrier) (_ : G.Braided),
      (∃ _ : (e.functor ⋙ DrinfeldCocenter.forget Φ.carrier).Additive,
        (e.functor ⋙ DrinfeldCocenter.forget Φ.carrier).Linear ℂ) ∧
      IsTensorFunctor ℂ G ∧ G.IsEquivalence ∧ Nonempty (LeftLinearOver G e.functor) := by
  obtain ⟨r, e, G, hG, ι, hl, hT, hE, -, hnat, hbr, hass, hun⟩ := h
  refine ⟨r, e, G, hG, hl, hT, hE, ⟨
    { iso := fun b a => cocentreIsoMk (ι b a) fun U => (hbr b a U).symm
      naturality_left := fun {b b'} f a => cocentre_hom_ext ?_
      naturality_right := fun b {a a'} g => cocentre_hom_ext ?_
      associativity := fun b b' a => cocentre_hom_ext ?_
      unitality := fun a => cocentre_hom_ext ?_ }⟩⟩
  · have h := hnat f (𝟙 a)
    rw [actionHom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      tensorHom_id] at h
    exact h
  · have h := hnat (𝟙 b) g
    rw [id_actionHom, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      id_tensorHom] at h
    exact h
  · exact (hass b b' a).symm
  · exact (hun a).symm

/-- Two categories on which braided categories act as the centre of `Φ` acts on its cocentre are
equivalent as module categories, through a braided equivalence of the categories that act. -/
theorem exists_equivalence_of_isCocentreModule (h : IsCocentreModule B A Φ m)
    (h' : IsCocentreModule B' A' Φ m') :
    ∃ (U : B ⥤ B') (_ : U.Braided) (F : A ⥤ A') (_ : F.Additive), IsTensorFunctor ℂ U ∧
      U.IsEquivalence ∧ F.Linear ℂ ∧ F.IsEquivalence ∧ Nonempty (LeftLinearOver U F) := by
  obtain ⟨r, e, G, hG, hl, hT, hE, ⟨l⟩⟩ := exists_leftLinearOver_of_isCocentreModule h
  obtain ⟨r', e', G', hG', hl', hT', hE', ⟨l'⟩⟩ := exists_leftLinearOver_of_isCocentreModule h'
  let _ := @centreAction Φ.carrier _ _ r
  let _ := @centreAction Φ.carrier _ _ r'
  let D := changeDuals r r'
  have hD : D.IsEquivalence := isEquivalence_changeDuals r r'
  let g := G'.asEquivalence
  let _ : g.functor.Braided := hG'
  let _ : g.inverse.Braided := inverseBraided g
  let U := G ⋙ g.inverse
  let F := e.functor ⋙ D ⋙ e'.inverse
  have hg : g.IsMonoidal := isMonoidal_inverseMonoidal g
  let c : g.inverse ⋙ g.functor ≅ 𝟭 _ := g.counitIso
  have hc : NatTrans.IsMonoidal c.hom := inferInstanceAs (NatTrans.IsMonoidal g.counit)
  let κ : G ⋙ 𝟭 _ ≅ U ⋙ g.functor :=
    Functor.isoWhiskerLeft G c.symm ≪≫ (Functor.associator _ _ _).symm
  have hκ : NatTrans.IsMonoidal κ.hom := by
    have : NatTrans.IsMonoidal c.symm.hom := inferInstanceAs (NatTrans.IsMonoidal c.inv)
    have : NatTrans.IsMonoidal (Functor.isoWhiskerLeft G c.symm).hom :=
      inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft G c.symm.hom))
    have : NatTrans.IsMonoidal (Functor.associator G g.inverse g.functor).symm.hom :=
      inferInstanceAs (NatTrans.IsMonoidal (Functor.associator G g.inverse g.functor).inv)
    exact inferInstanceAs (NatTrans.IsMonoidal (_ ≫ _))
  let θ : F ⋙ e'.functor ≅ e.functor ⋙ D :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.functor
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D e'.counitIso ≪≫ D.rightUnitor)
  let K := e'.functor ⋙ @DrinfeldCocenter.forget Φ.carrier _ _ r'
  obtain ⟨_, _⟩ := hl
  obtain ⟨_, _⟩ := hl'
  let i : e.functor ⋙ @DrinfeldCocenter.forget Φ.carrier _ _ r ≅ F ⋙ K :=
    Functor.isoWhiskerRight θ.symm (@DrinfeldCocenter.forget Φ.carrier _ _ r')
  have := Functor.additive_of_iso i
  have := Functor.linear_of_iso ℂ i
  have hF : F.Additive := F.additive_of_comp_faithful K
  have hF' : F.Linear ℂ := ⟨fun f r => K.map_injective (by
    simpa only [Functor.comp_map, K.map_smul] using (F ⋙ K).map_smul r f)⟩
  have : g.functor.Additive := hT'.additive
  have : g.functor.Linear ℂ := hT'.linear
  have : g.inverse.Additive := g.inverse_additive
  have : g.inverse.Linear ℂ := g.inverseLinear ℂ
  exact ⟨U, inferInstance, F, hF, hT.comp (IsTensorFunctor.of_isEquivalence g.inverse),
    inferInstance, hF', inferInstance,
    ⟨leftLinearOverOfComp (((l.comp (changeDualsLinear r r')).ofIso κ).ofNatIso θ) l'⟩⟩

end FurtherNotions

end
