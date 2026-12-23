/-
Half-braided endofunctors as module 2-functors over the endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeComparison

/-!
# The pseudofunctor from half-braided endofunctors to module 2-functors

The endofunctors of a module 2-category `M` act on `M` by evaluation. A half-braided endofunctor of
`M` is a module 2-functor over this action, a 1-morphism of half-braided endofunctors a module
transformation, and a 2-morphism a module modification. Composites and identities are kept.

* `FurtherProofs.EmergentFermions.sharpMap`: the module transformation of a 1-morphism.
* `FurtherProofs.EmergentFermions.sharp`: the pseudofunctor.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Compatible 2-morphisms commute with the cells read back. -/
theorem core_modification {p q p' q' : Q} {F₁ G₁ : p ⟶ q} {F₂ G₂ f g : p' ⟶ q'} {h' : q ⟶ q'}
    {h : p ⟶ p'} {R : F₁ ⟶ G₁} {L : F₂ ⟶ G₂} {η : f ⟶ g} (r₁ : F₂ ≅ f) (r₂ : G₂ ≅ g)
    (γ : F₁ ≫ h' ≅ h ≫ F₂) (δ : G₁ ≫ h' ≅ h ≫ G₂) (hL : L ≫ r₂.hom = r₁.hom ≫ η)
    (hc : R ▷ h' ≫ δ.hom = γ.hom ≫ h ◁ L) :
    h ◁ η ≫ (whiskerLeftIso h r₂.symm ≪≫ δ.symm).hom =
      (whiskerLeftIso h r₁.symm ≪≫ γ.symm).hom ≫ R ▷ h' := by
  have e : η ≫ r₂.inv = r₁.inv ≫ L := by
    rw [Iso.comp_inv_eq, Category.assoc, hL, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, e, Bicategory.whiskerLeft_comp_assoc,
    ← cancel_mono δ.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hc, Iso.inv_hom_id_assoc]

/-- A trivialisation next to an identity. -/
theorem core_trivUnit {b : Q} {i : b ⟶ b} (e : i ≅ 𝟙 b) :
    (whiskerRightIso e (𝟙 b) ≪≫ λ_ (𝟙 b)).hom = (ρ_ i).hom ≫ e.hom := by
  simp [unitors_equal]

/-- The cell of an identity, read back. -/
theorem core_sharpId {a b : Q} (t : a ⟶ b) {i : b ⟶ b} {j : a ⟶ a} (e r : i ≅ 𝟙 b)
    (e' r' : j ≅ 𝟙 a) (hr : r.hom = e.hom) (hr' : r'.hom = e'.hom) :
    (whiskerLeftIso t r.symm ≪≫ (whiskerRightIso e' t ≪≫ λ_ t ≪≫ (ρ_ t).symm ≪≫
        whiskerLeftIso t e.symm).symm).hom =
      (ρ_ t ≪≫ (λ_ t).symm ≪≫ whiskerRightIso r'.symm t).hom := by
  obtain rfl : r = e := Iso.ext hr
  obtain rfl : r' = e' := Iso.ext hr'
  simp

/-- The cell of a composite, read back. -/
theorem core_sharpComp {a b a' b' a'' b'' : Q} {t : a ⟶ b} {t' : a' ⟶ b'} {t'' : a'' ⟶ b''}
    {F₁ : a ⟶ a'} {G₁ : a' ⟶ a''} {H₁ : a ⟶ a''} {F₂ f : b ⟶ b'} {G₂ g : b' ⟶ b''} {H₂ : b ⟶ b''}
    (γ : F₁ ≫ t' ≅ t ≫ F₂) (δ : G₁ ≫ t'' ≅ t' ≫ G₂) (L : H₂ ≅ F₂ ≫ G₂) (R : H₁ ≅ F₁ ≫ G₁)
    (ef : F₂ ≅ f) (eg : G₂ ≅ g) (eh : H₂ ≅ f ≫ g) (P : F₁ ≫ G₁ ≅ H₁)
    (h : Reads L.hom eh (readComp ef eg) (𝟙 _)) (hP : R.inv = P.hom) :
    (whiskerLeftIso t eh.symm ≪≫ (whiskerRightIso R t'' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso F₁ δ ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso γ G₂ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso t L.symm).symm).hom =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso t ef.symm ≪≫ γ.symm) g ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso F₁ (whiskerLeftIso t' eg.symm ≪≫ δ.symm) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso P t'').hom := by
  obtain rfl : eh = L ≪≫ readComp ef eg := Iso.ext (by simpa [Reads] using h.symm)
  have e : t ◁ F₂ ◁ eg.inv ≫ (α_ t F₂ G₂).inv ≫ γ.inv ▷ G₂ ≫ (α_ F₁ t' G₂).hom =
      (α_ t F₂ g).inv ≫ γ.inv ▷ g ≫ (α_ F₁ t' g).hom ≫ F₁ ◁ t' ◁ eg.inv := by
    calc
      _ = 𝟙 _ ⊗≫ ((t ≫ F₂) ◁ eg.inv ≫ γ.inv ▷ G₂) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  have e' : t ◁ f ◁ eg.inv ≫ t ◁ ef.inv ▷ G₂ = t ◁ ef.inv ▷ g ≫ t ◁ F₂ ◁ eg.inv := by
    rw [← Bicategory.whiskerLeft_comp, whisker_exchange, Bicategory.whiskerLeft_comp]
  simp [reassoc_of% e, reassoc_of% e', hP]

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

/-- Composites next to an identity are compared as by the evaluation action. -/
theorem cellApp_rightComp_inv (G : LinearModuleEnd k A) {F F' F'' : LinearModuleEnd k A}
    (f : F ⟶ F') (g : F' ⟶ F'') (m : M) :
    cellApp k A (rightComp (S := (LinearModuleEnd.monoidal k A).toTensorAssociator) f g G).inv m =
      ((evalModule k A).actComp (𝟙 G) (𝟙 G) (f.hom.trans.app m) (g.hom.trans.app m) ≪≫
        (evalModule k A).actHomIso (λ_ (𝟙 G)) (Iso.refl _)).hom := by
  have e : cellIso k A ((LinearModuleEnd.monoidal k A).tensor.mapComp (f ×ₘ 𝟙 G) (g ×ₘ 𝟙 G)) m =
      evalComp k A (𝟙 G ×ₘ f.hom.trans.app m) (𝟙 G ×ₘ g.hom.trans.app m) :=
    Iso.ext (HigherFusion.LinearModuleEnd.cellApp_mapComp k A f g (𝟙 G) (𝟙 G) m)
  exact congrArg (· ≫ _) (congrArg Iso.inv e)

variable {X Y Z : HalfBraided (LinearModuleEnd.monoidal k A)}

/-- A 1-morphism of half-braided endofunctors is a module transformation over the
endofunctors. -/
def sharpMap (f : X ⟶ Y) : sharpFunctor X ⟶ sharpFunctor Y :=
  transformationOfComparison (F := sharpFunctor X) (G := sharpFunctor Y) (sharpHom f)
    (sharpComparison f) (sharpComparison_natural f) (sharpComparison_assoc f)

/-- A 2-morphism of half-braided endofunctors is a module modification over the endofunctors. -/
theorem sharpMap₂_mem {f g : X ⟶ Y} (η : f ⟶ g) :
    ModuleTwoFunctor.Transformation.IsModuleModification (θ := sharpMap f) (θ' := sharpMap g)
      η.1.hom.1 :=
  fun G m ↦ core_modification (Q := M) _ _ (cellIso k A (TwoHalfBraiding.Hom.cell f G) m)
    (cellIso k A (TwoHalfBraiding.Hom.cell g G) m) (OppEnd.reads_rightMap₂ k A η.1 G m)
    (congrArg (fun η ↦ cellApp k A η m) (η.2 G))

/-- A 2-morphism of half-braided endofunctors as a module modification. -/
def sharpMap₂ {f g : X ⟶ Y} (η : f ⟶ g) : sharpMap f ⟶ sharpMap g := ⟨η.1.hom.1, sharpMap₂_mem η⟩

/-- Module transformations with equal comparisons are related by the identity. -/
theorem isModuleModification_id_of_eq {F G : ModuleTwoFunctor (evalModule k A) (evalModule k A)}
    {θ : F.toPseudofunctor ⟶ G.toPseudofunctor} {H : LinearModuleEnd k A} {m : M}
    {κ κ' : F.χApp H m ≫ θ.app ((evalModule k A).actObj H m) ≅
      (evalModule k A).actHom (𝟙 H) (θ.app m) ≫ G.χApp H m} (h : κ'.hom = κ.hom) :
    F.χApp H m ◁ (𝟙 (θ.app ((evalModule k A).actObj H m))) ≫ κ'.hom =
      κ.hom ≫ (evalModule k A).act.map₂ (𝟙 (𝟙 H) ×ₘ 𝟙 (θ.app m)) ▷ G.χApp H m := by
  change _ = _ ≫ (evalModule k A).act.map₂ (𝟙 (𝟙 H ×ₘ θ.app m)) ▷ G.χApp H m
  rw [(evalModule k A).act.map₂_id, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
    Category.id_comp, Category.comp_id, h]

/-- The identity is kept. -/
theorem sharpMap_id_mem (X : HalfBraided (LinearModuleEnd.monoidal k A)) :
    ModuleTwoFunctor.Transformation.IsModuleModification (θ := sharpMap (𝟙 X))
      (θ' := 𝟙 (sharpFunctor X)) (𝟙 (𝟙 X.obj.1.toPseudofunctor)) :=
  fun G m ↦ isModuleModification_id_of_eq (core_sharpId (Q := M) (sharpApp X G m)
    (cellIso k A ((LinearModuleEnd.monoidal k A).toTensorAssociator.tensorIdIso G X.obj) m)
    (OppEnd.readRight k A (𝟙 X.obj) G m)
    (cellIso k A ((LinearModuleEnd.monoidal k A).toTensorAssociator.tensorIdIso X.obj G) m)
    ((evalModule k A).actIdIso G (X.obj.1.obj m))
    ((core_trivUnit (Q := M) (X.obj.1.mapId _)).trans
      (HigherFusion.LinearModuleEnd.cellApp_tensorIdIso k A G X.obj m).symm)
    (HigherFusion.LinearModuleEnd.cellApp_tensorIdIso k A X.obj G m).symm).symm

/-- Composites are kept. -/
theorem sharpMap_comp_mem (f : X ⟶ Y) (g : Y ⟶ Z) :
    ModuleTwoFunctor.Transformation.IsModuleModification (θ := sharpMap (f ≫ g))
      (θ' := sharpMap f ≫ sharpMap g) (𝟙 (sharpHom f ≫ sharpHom g)) :=
  fun G m ↦ isModuleModification_id_of_eq
    (core_sharpComp (Q := M) (cellIso k A (TwoHalfBraiding.Hom.cell f G) m)
      (cellIso k A (TwoHalfBraiding.Hom.cell g G) m)
      (cellIso k A (leftComp (S := (LinearModuleEnd.monoidal k A).toTensorAssociator) G
        (TwoHalfBraiding.Hom.hom f) (TwoHalfBraiding.Hom.hom g)) m)
      (cellIso k A (rightComp (S := (LinearModuleEnd.monoidal k A).toTensorAssociator)
        (TwoHalfBraiding.Hom.hom f) (TwoHalfBraiding.Hom.hom g) G) m)
      (OppEnd.readRight k A (TwoHalfBraiding.Hom.hom f) G m)
      (OppEnd.readRight k A (TwoHalfBraiding.Hom.hom g) G m)
      (OppEnd.readRight k A (TwoHalfBraiding.Hom.hom f ≫ TwoHalfBraiding.Hom.hom g) G m)
      ((evalModule k A).actComp (𝟙 G) (𝟙 G) ((sharpHom f).app m) ((sharpHom g).app m) ≪≫
        (evalModule k A).actHomIso (λ_ (𝟙 G)) (Iso.refl _))
      ((OppEnd.reads_rightComp k A _ _ G m).of_eq
        (congrArg (fun e : _ ≅ _ ↦ cellApp k A e.hom m) (tensorLeftBy_mapComp G _ _)) rfl)
      (cellApp_rightComp_inv G _ _ m)).symm

/-- **Half-braided endofunctors as module 2-functors over the endofunctors.** -/
def sharp : HalfBraided (LinearModuleEnd.monoidal k A) ⥤ᵖ LinearModuleEnd k (evalModule k A) where
  obj X := sharpObj X
  map f := InducedBicategory.mkHom (sharpMap f)
  map₂ η := InducedBicategory.mkHom₂ (sharpMap₂ η)
  map₂_id f := InducedBicategory.hom₂_ext (Subtype.ext rfl)
  map₂_comp η θ := InducedBicategory.hom₂_ext (Subtype.ext rfl)
  mapId X := InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Iso.refl (𝟙 X.obj.1.toPseudofunctor)) (sharpMap_id_mem X))
  mapComp f g := InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Iso.refl (sharpHom f ≫ sharpHom g)) (sharpMap_comp_mem f g))
  map₂_whisker_left f g h η := by
    refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m ↦ ?_))
    change (sharpHom f).app m ◁ cellApp k A η.1 m =
      𝟙 _ ≫ (sharpHom f).app m ◁ cellApp k A η.1 m ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  map₂_whisker_right η h := by
    refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m ↦ ?_))
    change cellApp k A η.1 m ▷ (sharpHom h).app m =
      𝟙 _ ≫ cellApp k A η.1 m ▷ (sharpHom h).app m ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  map₂_associator f g h := by
    refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m ↦ ?_))
    change (α_ ((sharpHom f).app m) ((sharpHom g).app m) ((sharpHom h).app m)).hom =
      𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp
  map₂_left_unitor f := by
    refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m ↦ ?_))
    change (λ_ ((sharpHom f).app m)).hom = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom
    simp
  map₂_right_unitor f := by
    refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m ↦ ?_))
    change (ρ_ ((sharpHom f).app m)).hom = 𝟙 _ ≫ _ ◁ 𝟙 _ ≫ (ρ_ _).hom
    simp

end FurtherProofs.EmergentFermions

end
