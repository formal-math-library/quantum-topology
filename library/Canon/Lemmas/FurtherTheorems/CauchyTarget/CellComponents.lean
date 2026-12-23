/-
Components of the structure 2-cells of a completed tensor product at pure tensors.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid
import Canon.Lemmas.FurtherTheorems.CauchyTarget.BraidedCells

/-!
# Components of 2-cells at pure tensors

The value of a 2-cell of `2Vect_k` at an object is its component there.

* `cellApp_comp`, `cellApp_whiskerLeft`, ...: the components of the 2-cells of the bicategory.
* `appIso_of_iso`: a component may be computed at an isomorphic object.
* `appIso_assocNat_pure`, `appIso_pentagonator_pure`, `appIso_hexR_pure`, ...: the components at
  pure tensors of the structure 2-cells of a completed tensor product, through the identifications
  `(F ⊗ G)(x ⊠ y) ≅ F x ⊠ G y`, `(x ⊠ y) ⊠ z ≅ x ⊠ (y ⊠ z)`, `x ⊠ y ≅ y ⊠ x`.
-/

universe u

open CategoryTheory Bicategory HandleCalculus.CompletedTensor
open scoped CategoryTheory.Prod

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k]

section Components

variable {C D E F' : TwoVect.{u, u, u + 1} k}

/-- The value of a composite 1-cell at an object. -/
theorem linFunctor_comp_obj (F : C ⟶ D) (G : D ⟶ E) (x : Ob C) :
    (linFunctor (F ≫ G)).obj x = (linFunctor G).obj ((linFunctor F).obj x) :=
  rfl

/-- The value of a composite 1-cell at a morphism. -/
theorem linFunctor_comp_map (F : C ⟶ D) (G : D ⟶ E) {x y : Ob C} (f : x ⟶ y) :
    (linFunctor (F ≫ G)).map f = (linFunctor G).map ((linFunctor F).map f) :=
  rfl

/-- The value of a composite 1-cell at an isomorphism. -/
theorem linFunctor_comp_mapIso (F : C ⟶ D) (G : D ⟶ E) {x y : Ob C} (e : x ≅ y) :
    (linFunctor (F ≫ G)).mapIso e = (linFunctor G).mapIso ((linFunctor F).mapIso e) :=
  Iso.ext rfl

/-- The value of an identity 1-cell at an object. -/
theorem linFunctor_id_obj (x : Ob C) : (linFunctor (𝟙 C)).obj x = x :=
  rfl

/-- The value of an identity 1-cell at an isomorphism. -/
theorem linFunctor_id_mapIso {x y : Ob C} (e : x ≅ y) : (linFunctor (𝟙 C)).mapIso e = e :=
  Iso.ext rfl

/-- The component of a composite of 2-cells is the composite of the components. -/
theorem cellApp_comp {F G H : C ⟶ D} (η : F ⟶ G) (θ : G ⟶ H) (x : Ob C) :
    cellApp (η ≫ θ) x = cellApp η x ≫ cellApp θ x :=
  rfl

/-- The component of an identity 2-cell is an identity. -/
theorem cellApp_id (F : C ⟶ D) (x : Ob C) : cellApp (𝟙 F) x = 𝟙 ((linFunctor F).obj x) :=
  rfl

/-- The component of a left whiskering. -/
theorem cellApp_whiskerLeft (F : C ⟶ D) {G H : D ⟶ E} (η : G ⟶ H) (x : Ob C) :
    cellApp (F ◁ η) x = cellApp η ((linFunctor F).obj x) :=
  rfl

/-- The component of a right whiskering. -/
theorem cellApp_whiskerRight {F G : C ⟶ D} (η : F ⟶ G) (H : D ⟶ E) (x : Ob C) :
    cellApp (η ▷ H) x = (linFunctor H).map (cellApp η x) :=
  rfl

/-- The components of the associator are identities. -/
theorem cellApp_associator_hom (F : C ⟶ D) (G : D ⟶ E) (H : E ⟶ F') (x : Ob C) :
    cellApp (α_ F G H).hom x = 𝟙 ((linFunctor H).obj ((linFunctor G).obj ((linFunctor F).obj x))) :=
  rfl

/-- The components of the inverse associator are identities. -/
theorem cellApp_associator_inv (F : C ⟶ D) (G : D ⟶ E) (H : E ⟶ F') (x : Ob C) :
    cellApp (α_ F G H).inv x = 𝟙 ((linFunctor H).obj ((linFunctor G).obj ((linFunctor F).obj x))) :=
  rfl

/-- The components of the left unitor are identities. -/
theorem cellApp_leftUnitor_hom (F : C ⟶ D) (x : Ob C) :
    cellApp (λ_ F).hom x = 𝟙 ((linFunctor F).obj x) :=
  rfl

/-- The components of the inverse left unitor are identities. -/
theorem cellApp_leftUnitor_inv (F : C ⟶ D) (x : Ob C) :
    cellApp (λ_ F).inv x = 𝟙 ((linFunctor F).obj x) :=
  rfl

/-- The components of the right unitor are identities. -/
theorem cellApp_rightUnitor_hom (F : C ⟶ D) (x : Ob C) :
    cellApp (ρ_ F).hom x = 𝟙 ((linFunctor F).obj x) :=
  rfl

/-- The components of the inverse right unitor are identities. -/
theorem cellApp_rightUnitor_inv (F : C ⟶ D) (x : Ob C) :
    cellApp (ρ_ F).inv x = 𝟙 ((linFunctor F).obj x) :=
  rfl

/-- A component may be computed at an isomorphic object. -/
theorem cellApp_of_iso {F G : C ⟶ D} (η : F ⟶ G) {x y : Ob C} (e : x ≅ y) :
    cellApp η x =
      (linFunctor F).map e.hom ≫ cellApp η y ≫ (linFunctor G).map e.inv := by
  have h : (linFunctor F).map e.hom ≫ cellApp η y = cellApp η x ≫ (linFunctor G).map e.hom :=
    η.hom.toNatTrans.naturality e.hom
  calc cellApp η x
      = cellApp η x ≫ (linFunctor G).map e.hom ≫ (linFunctor G).map e.inv := by
        rw [← (linFunctor G).map_comp, e.hom_inv_id, (linFunctor G).map_id, Category.comp_id]
    _ = _ := by rw [← Category.assoc, ← h, Category.assoc]

/-- The component of a composite of invertible 2-cells. -/
theorem appIso_trans {F G H : C ⟶ D} (e : F ≅ G) (e' : G ≅ H) (x : Ob C) :
    appIso (e ≪≫ e') x = appIso e x ≪≫ appIso e' x :=
  rfl

/-- The component of an inverse invertible 2-cell. -/
theorem appIso_symm {F G : C ⟶ D} (e : F ≅ G) (x : Ob C) : appIso e.symm x = (appIso e x).symm :=
  rfl

/-- The component of an identity invertible 2-cell. -/
theorem appIso_refl (F : C ⟶ D) (x : Ob C) :
    appIso (Iso.refl F) x = Iso.refl ((linFunctor F).obj x) :=
  rfl

/-- The component of an associator is an identity. -/
theorem appIso_associator (F : C ⟶ D) (G : D ⟶ E) (H : E ⟶ F') (x : Ob C) :
    appIso (α_ F G H) x =
      Iso.refl ((linFunctor H).obj ((linFunctor G).obj ((linFunctor F).obj x))) :=
  rfl

/-- A component of an invertible 2-cell may be computed at an isomorphic object. -/
theorem appIso_of_iso {F G : C ⟶ D} (η : F ≅ G) {x y : Ob C} (e : x ≅ y) :
    appIso η x = (linFunctor F).mapIso e ≪≫ appIso η y ≪≫ ((linFunctor G).mapIso e).symm :=
  Iso.ext (cellApp_of_iso η.hom e)

/-- The component of the 2-cell of an invertible 2-cell, as that of an isomorphism. -/
theorem cellApp_hom_eq {F G : C ⟶ D} (e : F ≅ G) (x : Ob C) : cellApp e.hom x = (appIso e x).hom :=
  rfl

/-- The component of the inverse of an invertible 2-cell, as that of an isomorphism. -/
theorem cellApp_inv_eq {F G : C ⟶ D} (e : F ≅ G) (x : Ob C) :
    cellApp e.inv x = (appIso e x).symm.hom :=
  rfl

/-- The inverse of the component of an invertible 2-cell. -/
theorem appIso_inv {F G : C ⟶ D} (e : F ≅ G) (x : Ob C) : (appIso e x).inv = cellApp e.inv x :=
  rfl

end Components

section Completed

variable (V : CompletedSymMonBicat k) {C C' C'' D D' D'' : TwoVect.{u, u, u + 1} k}

/-- The component at a pure tensor of a tensor product of 2-cells. -/
theorem cellApp_map₂_pure {F F' : C ⟶ C'} {G G' : D ⟶ D'} (η : F ⟶ F') (θ : G ⟶ G') (x : Ob C)
    (y : Ob D) :
    cellApp (V.monoidal.tensor.map₂ (η ×ₘ θ)) (V.box.pure x y) =
      (V.box.mapPure F G x y).hom ≫ V.box.pureHom (cellApp η x) (cellApp θ y) ≫
        (V.box.mapPure F' G' x y).inv :=
  (Iso.eq_comp_inv (V.box.mapPure F' G' x y)).2 (V.box.boxMap_map₂ η θ x y) |>.trans
    (Category.assoc _ _ _)

/-- The component at a pure tensor of a tensor product of invertible 2-cells. -/
theorem cellApp_tensorHomIso_pure {F F' : C ⟶ C'} {G G' : D ⟶ D'} (e₁ : F ≅ F') (e₂ : G ≅ G')
    (x : Ob C) (y : Ob D) :
    cellApp (V.monoidal.tensorHomIso e₁ e₂).hom (V.box.pure x y) =
      (V.box.mapPure F G x y).hom ≫
        V.box.pureHom (cellApp e₁.hom x) (cellApp e₂.hom y) ≫
          (V.box.mapPure F' G' x y).inv :=
  cellApp_map₂_pure V e₁.hom e₂.hom x y

/-- The component at a pure tensor of the comparison `1 ⊗ 1 ≅ 1`. -/
theorem cellApp_tensorIdIso_pure (x : Ob C) (y : Ob D) :
    cellApp (V.monoidal.tensorIdIso C D).hom (V.box.pure x y) =
      (V.box.mapPure (𝟙 C) (𝟙 D) x y).hom :=
  V.box.boxMap_id C D x y

/-- The component at a pure tensor of the inverse of the comparison `1 ⊗ 1 ≅ 1`. -/
theorem cellApp_tensorIdIso_inv_pure (x : Ob C) (y : Ob D) :
    cellApp (V.monoidal.tensorIdIso C D).inv (V.box.pure x y) =
      (V.box.mapPure (𝟙 C) (𝟙 D) x y).inv := by
  have h := appIso_inv (V.monoidal.tensorIdIso C D) (V.box.pure x y)
  rw [← h]
  exact congrArg Iso.inv (Iso.ext (cellApp_tensorIdIso_pure V x y) :
    appIso (V.monoidal.tensorIdIso C D) (V.box.pure x y) = V.box.mapPure (𝟙 C) (𝟙 D) x y)

/-- The component at a pure tensor of the tensorator. -/
theorem cellApp_tensorator_pure (F : C ⟶ C') (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'')
    (x : Ob C) (y : Ob D) :
    cellApp (tensorator V.monoidal.tensor F F' G G').hom (V.box.pure x y) =
      (linFunctor (V.monoidal.tensorHom F' G')).map (V.box.mapPure F G x y).hom ≫
        (V.box.mapPure F' G' ((linFunctor F).obj x) ((linFunctor G).obj y)).hom ≫
          (V.box.mapPure (F ≫ F') (G ≫ G') x y).inv :=
  (Iso.eq_comp_inv (V.box.mapPure (F ≫ F') (G ≫ G') x y)).2
    (V.box.boxMap_comp F F' G G' x y) |>.trans (Category.assoc _ _ _)

/-- The composite of two pure tensors of isomorphisms. -/
theorem pureIso_trans {x x' x'' : Ob C} {y y' y'' : Ob D} (f : x ≅ x') (f' : x' ≅ x'') (g : y ≅ y')
    (g' : y' ≅ y'') : pureIso V f g ≪≫ pureIso V f' g' = pureIso V (f ≪≫ f') (g ≪≫ g') :=
  Iso.ext (pureHom_comp V.box f.hom f'.hom g.hom g'.hom).symm

/-- The pure tensor of identities, as isomorphisms. -/
theorem pureIso_refl (x : Ob C) (y : Ob D) :
    pureIso V (Iso.refl x) (Iso.refl y) = Iso.refl (V.box.pure x y) :=
  Iso.ext (pureHom_id V.box x y)

/-- Two successive images of pure tensors of isomorphisms merge. -/
theorem mapIso_pureIso_trans {E : Type*} [Category* E]
    (F : Ob (V.monoidal.tensorObj C D) ⥤ E) {x x' x'' : Ob C} {y y' y'' : Ob D} (f : x ≅ x')
    (f' : x' ≅ x'') (g : y ≅ y') (g' : y' ≅ y'') :
    F.mapIso (pureIso V f g) ≪≫ F.mapIso (pureIso V f' g') =
      F.mapIso (pureIso V (f ≪≫ f') (g ≪≫ g')) := by
  rw [← Functor.mapIso_trans, pureIso_trans]

/-- Two successive images of pure tensors of isomorphisms merge, before a further isomorphism. -/
theorem mapIso_pureIso_trans_assoc {E : Type*} [Category* E]
    (F : Ob (V.monoidal.tensorObj C D) ⥤ E) {x x' x'' : Ob C} {y y' y'' : Ob D} (f : x ≅ x')
    (f' : x' ≅ x'') (g : y ≅ y') (g' : y' ≅ y'') {z : E} (h : F.obj (V.box.pure x'' y'') ≅ z) :
    F.mapIso (pureIso V f g) ≪≫ F.mapIso (pureIso V f' g') ≪≫ h =
      F.mapIso (pureIso V (f ≪≫ f') (g ≪≫ g')) ≪≫ h := by
  rw [← Iso.trans_assoc, mapIso_pureIso_trans]

/-- The inverse of a pure tensor of isomorphisms. -/
theorem pureIso_symm {x x' : Ob C} {y y' : Ob D} (f : x ≅ x') (g : y ≅ y') :
    (pureIso V f g).symm = pureIso V f.symm g.symm :=
  rfl

/-- The identification `(F ⊗ G)(x ⊠ y) ≅ F x ⊠ G y` is natural in isomorphisms. -/
theorem mapIso_pureIso (F : C ⟶ C') (G : D ⟶ D') {x x' : Ob C} {y y' : Ob D} (f : x ≅ x')
    (g : y ≅ y') :
    (linFunctor (V.monoidal.tensorHom F G)).mapIso (pureIso V f g) =
      V.box.mapPure F G x y ≪≫ pureIso V ((linFunctor F).mapIso f) ((linFunctor G).mapIso g) ≪≫
        (V.box.mapPure F G x' y').symm := by
  ext
  simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact mapPure_natural V F G f.hom g.hom

/-- The component at a pure tensor of a tensor product of invertible 2-cells, as an
isomorphism. -/
theorem appIso_tensorHomIso_pure {F F' : C ⟶ C'} {G G' : D ⟶ D'} (e₁ : F ≅ F') (e₂ : G ≅ G')
    (x : Ob C) (y : Ob D) :
    appIso (V.monoidal.tensorHomIso e₁ e₂) (V.box.pure x y) =
      V.box.mapPure F G x y ≪≫ pureIso V (appIso e₁ x) (appIso e₂ y) ≪≫
        (V.box.mapPure F' G' x y).symm :=
  Iso.ext (cellApp_tensorHomIso_pure V e₁ e₂ x y)

/-- The component at a pure tensor of the tensorator, as an isomorphism. -/
theorem appIso_tensorator_pure (F : C ⟶ C') (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'')
    (x : Ob C) (y : Ob D) :
    appIso (tensorator V.monoidal.tensor F F' G G') (V.box.pure x y) =
      (linFunctor (V.monoidal.tensorHom F' G')).mapIso (V.box.mapPure F G x y) ≪≫
        V.box.mapPure F' G' ((linFunctor F).obj x) ((linFunctor G).obj y) ≪≫
          (V.box.mapPure (F ≫ F') (G ≫ G') x y).symm :=
  Iso.ext (cellApp_tensorator_pure V F F' G G' x y)

/-- The component at a pure tensor of the comparison `1 ⊗ 1 ≅ 1`, as an isomorphism. -/
theorem appIso_tensorIdIso_pure (x : Ob C) (y : Ob D) :
    appIso (V.monoidal.tensorIdIso C D) (V.box.pure x y) = V.box.mapPure (𝟙 C) (𝟙 D) x y :=
  Iso.ext (cellApp_tensorIdIso_pure V x y)

/-- The component at a pure tensor of the naturality square of the associator. -/
theorem appIso_assocNat_pure {E E' : TwoVect.{u, u, u + 1} k} (F : C ⟶ C') (G : D ⟶ D')
    (H : E ⟶ E') (x : Ob C) (y : Ob D) (z : Ob E) :
    appIso (V.monoidal.assocNat F G H) (V.box.pure (V.box.pure x y) z) =
      (linFunctor (V.monoidal.assocApp C' D' E')).mapIso
          (V.box.mapPure (V.monoidal.tensorHom F G) H (V.box.pure x y) z ≪≫
            pureIso V (V.box.mapPure F G x y) (Iso.refl ((linFunctor H).obj z))) ≪≫
        V.assocPure ((linFunctor F).obj x) ((linFunctor G).obj y) ((linFunctor H).obj z) ≪≫
        ((linFunctor (V.monoidal.tensorHom F (V.monoidal.tensorHom G H))).mapIso
            (V.assocPure x y z) ≪≫
          V.box.mapPure F (V.monoidal.tensorHom G H) x (V.box.pure y z) ≪≫
          pureIso V (Iso.refl ((linFunctor F).obj x)) (V.box.mapPure G H y z)).symm := by
  rw [← Iso.trans_assoc]
  exact Iso.ext ((Iso.eq_comp_inv _).2 (V.assocPure_map F G H x y z))

/-- The component at a pure tensor of the middle 2-unitor. -/
theorem appIso_middleApp_pure (x : Ob C) (y : Ob D) :
    appIso (V.monoidal.twoUnitors.middleApp C D) (V.box.pure (V.box.pure x V.unitObj) y) =
      ((linFunctor (V.monoidal.tensorHom (𝟙 C) (V.monoidal.tensorUnit.lApp D))).mapIso
          (V.assocPure x V.unitObj y) ≪≫
        V.box.mapPure (𝟙 C) (V.monoidal.tensorUnit.lApp D) x (V.box.pure V.unitObj y) ≪≫
        pureIso V (Iso.refl x) (V.leftPure y)) ≪≫
      (V.box.mapPure (V.monoidal.tensorUnit.rApp C) (𝟙 D) (V.box.pure x V.unitObj) y ≪≫
        pureIso V (V.rightPure x) (Iso.refl y)).symm := by
  exact Iso.ext ((Iso.eq_comp_inv _).2 (V.middleUnitor_pure x y))

/-- The component at a pure tensor of the comparison `(f ≫ g) ⊗ 1 ≅ (f ⊗ 1) ≫ (g ⊗ 1)`. -/
theorem appIso_tensorCompRight_pure (F : C ⟶ C') (F' : C' ⟶ C'') (x : Ob C) (y : Ob D) :
    appIso (V.monoidal.tensorCompRight F F' D) (V.box.pure x y) =
      V.box.mapPure (F ≫ F') (𝟙 D) x y ≪≫
        (V.box.mapPure F' (𝟙 D) ((linFunctor F).obj x) y).symm ≪≫
          ((linFunctor (V.monoidal.tensorHom F' (𝟙 D))).mapIso
            (V.box.mapPure F (𝟙 D) x y)).symm := by
  rw [TensorAssociator.tensorCompRight, appIso_trans, appIso_symm, appIso_tensorHomIso_pure,
    appIso_tensorator_pure, appIso_refl, show appIso (λ_ (𝟙 D)).symm y = Iso.refl y from rfl]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  erw [pureIso_refl, Iso.refl_trans, Iso.symm_self_id_assoc]
  rfl

/-- The component at a pure tensor of the comparison `1 ⊗ (f ≫ g) ≅ (1 ⊗ f) ≫ (1 ⊗ g)`. -/
theorem appIso_tensorCompLeft_pure (G : D ⟶ D') (G' : D' ⟶ D'') (x : Ob C) (y : Ob D) :
    appIso (V.monoidal.tensorCompLeft C G G') (V.box.pure x y) =
      V.box.mapPure (𝟙 C) (G ≫ G') x y ≪≫
        (V.box.mapPure (𝟙 C) G' x ((linFunctor G).obj y)).symm ≪≫
          ((linFunctor (V.monoidal.tensorHom (𝟙 C) G')).mapIso
            (V.box.mapPure (𝟙 C) G x y)).symm := by
  rw [TensorAssociator.tensorCompLeft, appIso_trans, appIso_symm, appIso_tensorHomIso_pure,
    appIso_tensorator_pure, appIso_refl, show appIso (λ_ (𝟙 C)).symm x = Iso.refl x from rfl]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  erw [pureIso_refl, Iso.refl_trans, Iso.symm_self_id_assoc]
  rfl

/-- The component at a pure tensor of `e ⊗ 1` for a 2-cell `e` from a composite of two 1-cells to
a composite of three. -/
theorem appIso_tensorRightIso₂₃_pure {a b c b' c' E : TwoVect.{u, u, u + 1} k}
    {x₁ : a ⟶ b} {x₂ : b ⟶ c} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ c}
    (e : x₁ ≫ x₂ ≅ y₁ ≫ y₂ ≫ y₃) (x : Ob a) (z : Ob E) :
    appIso (V.monoidal.tensorRightIso₂₃ e E) (V.box.pure x z) =
      (linFunctor (V.monoidal.tensorHom x₂ (𝟙 E))).mapIso (V.box.mapPure x₁ (𝟙 E) x z) ≪≫
        V.box.mapPure x₂ (𝟙 E) ((linFunctor x₁).obj x) z ≪≫
        pureIso V (appIso e x) (Iso.refl z) ≪≫
        ((linFunctor (V.monoidal.tensorHom y₃ (𝟙 E))).mapIso
            ((linFunctor (V.monoidal.tensorHom y₂ (𝟙 E))).mapIso (V.box.mapPure y₁ (𝟙 E) x z) ≪≫
              V.box.mapPure y₂ (𝟙 E) ((linFunctor y₁).obj x) z) ≪≫
          V.box.mapPure y₃ (𝟙 E) ((linFunctor y₂).obj ((linFunctor y₁).obj x)) z).symm := by
  rw [TensorAssociator.tensorRightIso₂₃, appIso_trans, appIso_trans, appIso_trans, appIso_symm,
    appIso_tensorCompRight_pure, appIso_tensorHomIso_pure, appIso_tensorCompRight_pure,
    show appIso (whiskerLeftIso (V.monoidal.tensorHom y₁ (𝟙 E))
      (V.monoidal.tensorCompRight y₂ y₃ E)) (V.box.pure x z) =
      appIso (V.monoidal.tensorCompRight y₂ y₃ E)
        ((linFunctor (V.monoidal.tensorHom y₁ (𝟙 E))).obj (V.box.pure x z)) from rfl,
    appIso_of_iso (V.monoidal.tensorCompRight y₂ y₃ E) (V.box.mapPure y₁ (𝟙 E) x z),
    appIso_tensorCompRight_pure, appIso_refl]
  simp only [Functor.mapIso_trans, linFunctor_comp_mapIso, Iso.trans_symm, Iso.symm_symm_eq,
    Iso.trans_assoc, Iso.symm_self_id_assoc, linFunctor_comp_obj, linFunctor_id_obj]

/-- The component at a pure tensor of `1 ⊗ e` for a 2-cell `e` from a composite of two 1-cells to
a composite of three. -/
theorem appIso_tensorLeftIso₂₃_pure {a b c b' c' E : TwoVect.{u, u, u + 1} k}
    {x₁ : a ⟶ b} {x₂ : b ⟶ c} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ c}
    (e : x₁ ≫ x₂ ≅ y₁ ≫ y₂ ≫ y₃) (z : Ob E) (x : Ob a) :
    appIso (V.monoidal.tensorLeftIso₂₃ E e) (V.box.pure z x) =
      (linFunctor (V.monoidal.tensorHom (𝟙 E) x₂)).mapIso (V.box.mapPure (𝟙 E) x₁ z x) ≪≫
        V.box.mapPure (𝟙 E) x₂ z ((linFunctor x₁).obj x) ≪≫
        pureIso V (Iso.refl z) (appIso e x) ≪≫
        ((linFunctor (V.monoidal.tensorHom (𝟙 E) y₃)).mapIso
            ((linFunctor (V.monoidal.tensorHom (𝟙 E) y₂)).mapIso (V.box.mapPure (𝟙 E) y₁ z x) ≪≫
              V.box.mapPure (𝟙 E) y₂ z ((linFunctor y₁).obj x)) ≪≫
          V.box.mapPure (𝟙 E) y₃ z ((linFunctor y₂).obj ((linFunctor y₁).obj x))).symm := by
  rw [TensorAssociator.tensorLeftIso₂₃, appIso_trans, appIso_trans, appIso_trans, appIso_symm,
    appIso_tensorCompLeft_pure, appIso_tensorHomIso_pure, appIso_tensorCompLeft_pure,
    show appIso (whiskerLeftIso (V.monoidal.tensorHom (𝟙 E) y₁)
      (V.monoidal.tensorCompLeft E y₂ y₃)) (V.box.pure z x) =
      appIso (V.monoidal.tensorCompLeft E y₂ y₃)
        ((linFunctor (V.monoidal.tensorHom (𝟙 E) y₁)).obj (V.box.pure z x)) from rfl,
    appIso_of_iso (V.monoidal.tensorCompLeft E y₂ y₃) (V.box.mapPure (𝟙 E) y₁ z x),
    appIso_tensorCompLeft_pure, appIso_refl]
  simp only [Functor.mapIso_trans, linFunctor_comp_mapIso, Iso.trans_symm, Iso.symm_symm_eq,
    Iso.trans_assoc, Iso.symm_self_id_assoc, linFunctor_comp_obj, linFunctor_id_obj]

/-- The component at a pure tensor of the interchanger. -/
theorem appIso_tensorInterchange_pure (F : C ⟶ C') (G : D ⟶ D') (x : Ob C) (y : Ob D) :
    appIso (V.monoidal.tensorInterchange F G) (V.box.pure x y) =
      (linFunctor (V.monoidal.tensorHom (𝟙 C') G)).mapIso (V.box.mapPure F (𝟙 D) x y) ≪≫
        V.box.mapPure (𝟙 C') G ((linFunctor F).obj x) y ≪≫
        ((linFunctor (V.monoidal.tensorHom F (𝟙 D'))).mapIso (V.box.mapPure (𝟙 C) G x y) ≪≫
          V.box.mapPure F (𝟙 D') x ((linFunctor G).obj y)).symm := by
  rw [TensorAssociator.tensorInterchange, appIso_trans, appIso_trans, appIso_symm,
    appIso_tensorHomIso_pure, appIso_tensorator_pure, appIso_tensorator_pure,
    show appIso (ρ_ F ≪≫ (λ_ F).symm) x = Iso.refl ((linFunctor F).obj x) from
      Iso.ext (Category.comp_id _),
    show appIso (λ_ G ≪≫ (ρ_ G).symm) y = Iso.refl ((linFunctor G).obj y) from
      Iso.ext (Category.comp_id _)]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  erw [pureIso_refl, Iso.refl_trans, Iso.symm_self_id_assoc, Iso.symm_self_id_assoc]
  rfl

/-- The component at a pure tensor of pure tensors of the interchanger of two 1-cells out of
tensor products. -/
theorem appIso_tensorInterchange₂_pure {E E' : TwoVect.{u, u, u + 1} k}
    (F : V.monoidal.tensorObj C C' ⟶ E) (G : V.monoidal.tensorObj D D' ⟶ E') (x : Ob C) (x' : Ob C')
    (y : Ob D) (y' : Ob D') :
    appIso (V.monoidal.tensorInterchange₂ F G)
        (V.box.pure (V.box.pure x x') (V.box.pure y y')) =
      (linFunctor (V.monoidal.tensorHom (𝟙 E) G)).mapIso
          (V.box.mapPure F (V.monoidal.tensorHom (𝟙 D) (𝟙 D')) (V.box.pure x x')
              (V.box.pure y y') ≪≫
            pureIso V (Iso.refl _) (V.box.mapPure (𝟙 D) (𝟙 D') y y')) ≪≫
        V.box.mapPure (𝟙 E) G ((linFunctor F).obj (V.box.pure x x')) (V.box.pure y y') ≪≫
        ((linFunctor (V.monoidal.tensorHom F (𝟙 E'))).mapIso
            (V.box.mapPure (V.monoidal.tensorHom (𝟙 C) (𝟙 C')) G (V.box.pure x x')
                (V.box.pure y y') ≪≫
              pureIso V (V.box.mapPure (𝟙 C) (𝟙 C') x x') (Iso.refl _)) ≪≫
          V.box.mapPure F (𝟙 E') (V.box.pure x x')
            ((linFunctor G).obj (V.box.pure y y'))).symm := by
  rw [TensorAssociator.tensorInterchange₂, appIso_trans, appIso_trans,
    appIso_tensorInterchange_pure,
    show ∀ {H H' : V.monoidal.tensorObj (V.monoidal.tensorObj C C')
          (V.monoidal.tensorObj D D') ⟶ _} (e : H ≅ H') (K : _ ⟶ V.monoidal.tensorObj E E'),
      appIso (whiskerRightIso e K) (V.box.pure (V.box.pure x x') (V.box.pure y y')) =
        (linFunctor K).mapIso (appIso e (V.box.pure (V.box.pure x x') (V.box.pure y y'))) from
      fun e K => Iso.ext rfl,
    show ∀ {H H' : V.monoidal.tensorObj (V.monoidal.tensorObj C C')
          (V.monoidal.tensorObj D D') ⟶ _} (e : H ≅ H') (K : _ ⟶ V.monoidal.tensorObj E E'),
      appIso (whiskerRightIso e K) (V.box.pure (V.box.pure x x') (V.box.pure y y')) =
        (linFunctor K).mapIso (appIso e (V.box.pure (V.box.pure x x') (V.box.pure y y'))) from
      fun e K => Iso.ext rfl,
    appIso_tensorHomIso_pure, appIso_tensorHomIso_pure, appIso_symm, appIso_tensorIdIso_pure,
    appIso_tensorIdIso_pure, appIso_refl, appIso_refl]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_symm, Iso.trans_assoc,
    Iso.symm_self_id_assoc]
  rfl

/-- The component at a pure tensor of the naturality square of the braiding. -/
theorem appIso_bNat_pure (F : C ⟶ C') (G : D ⟶ D') (x : Ob C) (y : Ob D) :
    appIso (V.symmetric.braiding.bNat F G) (V.box.pure x y) =
      (linFunctor (V.symmetric.braiding.bApp C' D')).mapIso (V.box.mapPure F G x y) ≪≫
        V.braidPure ((linFunctor F).obj x) ((linFunctor G).obj y) ≪≫
        ((linFunctor (V.monoidal.tensorHom G F)).mapIso (V.braidPure x y) ≪≫
          V.box.mapPure G F y x).symm := by
  rw [← Iso.trans_assoc]
  exact Iso.ext ((Iso.eq_comp_inv _).2 (V.braidPure_map F G x y))

/-- The component at a pure tensor of the pentagonator. -/
theorem appIso_pentagonator_pure {A A' : TwoVect.{u, u, u + 1} k} (x : Ob A) (y : Ob A')
    (z : Ob C) (t : Ob D) :
    appIso (V.monoidal.pentagonator.app A A' C D)
        (V.box.pure (V.box.pure (V.box.pure x y) z) t) =
      ((linFunctor (V.monoidal.tensorHom (𝟙 A) (V.monoidal.assocApp A' C D))).mapIso
          ((linFunctor (V.monoidal.assocApp A (V.monoidal.tensorObj A' C) D)).mapIso
              (V.box.mapPure (V.monoidal.assocApp A A' C) (𝟙 D)
                  (V.box.pure (V.box.pure x y) z) t ≪≫
                pureIso V (V.assocPure x y z) (Iso.refl t)) ≪≫
            V.assocPure x (V.box.pure y z) t) ≪≫
        V.box.mapPure (𝟙 A) (V.monoidal.assocApp A' C D) x (V.box.pure (V.box.pure y z) t) ≪≫
        pureIso V (Iso.refl x) (V.assocPure y z t)) ≪≫
      ((linFunctor (V.monoidal.assocApp A A' (V.monoidal.tensorObj C D))).mapIso
          (V.assocPure (V.box.pure x y) z t) ≪≫
        V.assocPure x y (V.box.pure z t)).symm :=
  Iso.ext ((Iso.eq_comp_inv _).2 (V.pentagonator_pure x y z t))

/-- The component at a pure tensor of the first hexagonator. -/
theorem appIso_hexR_pure {A A' : TwoVect.{u, u, u + 1} k} (x : Ob A) (y : Ob A') (z : Ob C) :
    appIso (V.symmetric.hexagonators.hexR A A' C) (V.box.pure (V.box.pure x y) z) =
      ((linFunctor (V.monoidal.assocApp A' C A)).mapIso
          ((linFunctor (V.symmetric.braiding.bApp A (V.monoidal.tensorObj A' C))).mapIso
              (V.assocPure x y z) ≪≫
            V.braidPure x (V.box.pure y z)) ≪≫
        V.assocPure y z x) ≪≫
      ((linFunctor (V.monoidal.tensorHom (𝟙 A') (V.symmetric.braiding.bApp A C))).mapIso
          ((linFunctor (V.monoidal.assocApp A' A C)).mapIso
              (V.box.mapPure (V.symmetric.braiding.bApp A A') (𝟙 C) (V.box.pure x y) z ≪≫
                pureIso V (V.braidPure x y) (Iso.refl z)) ≪≫
            V.assocPure y x z) ≪≫
        V.box.mapPure (𝟙 A') (V.symmetric.braiding.bApp A C) y (V.box.pure x z) ≪≫
        pureIso V (Iso.refl y) (V.braidPure x z)).symm :=
  Iso.ext ((Iso.eq_comp_inv _).2 (V.hexR_pure x y z))

/-- The component at a pure tensor of the second hexagonator. -/
theorem appIso_hexS_pure {A A' : TwoVect.{u, u, u + 1} k} (x : Ob A) (y : Ob A') (z : Ob C) :
    appIso (V.symmetric.hexagonators.hexS A A' C) (V.box.pure x (V.box.pure y z)) =
      ((linFunctor (V.monoidal.assocInvApp C A A')).mapIso
          ((linFunctor (V.symmetric.braiding.bApp (V.monoidal.tensorObj A A') C)).mapIso
              (transpose (V.monoidal.assocUnitIso _ _ _) (V.assocPure x y z)) ≪≫
            V.braidPure (V.box.pure x y) z) ≪≫
        transpose (V.monoidal.assocUnitIso _ _ _) (V.assocPure z x y)) ≪≫
      ((linFunctor (V.monoidal.tensorHom (V.symmetric.braiding.bApp A C) (𝟙 A'))).mapIso
          ((linFunctor (V.monoidal.assocInvApp A C A')).mapIso
              (V.box.mapPure (𝟙 A) (V.symmetric.braiding.bApp A' C) x (V.box.pure y z) ≪≫
                pureIso V (Iso.refl x) (V.braidPure y z)) ≪≫
            transpose (V.monoidal.assocUnitIso _ _ _) (V.assocPure x z y)) ≪≫
        V.box.mapPure (V.symmetric.braiding.bApp A C) (𝟙 A') (V.box.pure x z) y ≪≫
        pureIso V (V.braidPure x z) (Iso.refl y)).symm :=
  Iso.ext ((Iso.eq_comp_inv _).2 (V.hexS_pure x y z))

/-- The counit of the associator at the value of the associator cancels the unit. -/
theorem cellApp_assocCounitIso_assocApp {E : TwoVect.{u, u, u + 1} k}
    (p : Ob (V.monoidal.tensorObj (V.monoidal.tensorObj C D) E)) :
    (linFunctor (V.monoidal.assocApp C D E)).map
        (cellApp (V.monoidal.assocUnitIso C D E).hom p) ≫
      cellApp (V.monoidal.assocCounitIso C D E).hom
        ((linFunctor (V.monoidal.assocApp C D E)).obj p) = 𝟙 _ := by
  have h := congrArg (fun t => cellApp t p)
    (V.monoidal.assocAdjunction C D E).left_triangle
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom,
    Iso.refl_hom, whiskerRightIso_hom, cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight,
    cellApp_associator_hom, cellApp_id, cellApp_leftUnitor_hom, cellApp_rightUnitor_inv,
    linFunctor_comp_obj, linFunctor_id_obj, Category.comp_id, Category.id_comp,
    CategoryTheory.Functor.map_id] at h
  exact h

/-- The component at a pure tensor of the counit of the associator. -/
theorem appIso_assocCounitIso_pure {E : TwoVect.{u, u, u + 1} k} (x : Ob C) (y : Ob D) (z : Ob E) :
    appIso (V.monoidal.assocCounitIso C D E) (V.box.pure x (V.box.pure y z)) =
      (linFunctor (V.monoidal.assocApp C D E)).mapIso
          (transpose (V.monoidal.assocUnitIso _ _ _) (V.assocPure x y z)) ≪≫
        V.assocPure x y z := by
  have h : appIso (V.monoidal.assocCounitIso C D E)
        ((linFunctor (V.monoidal.assocApp C D E)).obj (V.box.pure (V.box.pure x y) z)) =
      ((linFunctor (V.monoidal.assocApp C D E)).mapIso
        (appIso (V.monoidal.assocUnitIso C D E) (V.box.pure (V.box.pure x y) z))).symm := by
    ext
    rw [Iso.symm_hom, ← Iso.hom_comp_eq_id]
    exact cellApp_assocCounitIso_assocApp V (V.box.pure (V.box.pure x y) z)
  rw [appIso_of_iso (V.monoidal.assocCounitIso C D E) (V.assocPure x y z).symm, h,
    transpose]
  simp only [linFunctor_comp_obj, linFunctor_id_obj, linFunctor_comp_mapIso, linFunctor_id_mapIso,
    Functor.mapIso_trans, Functor.mapIso_symm, Iso.symm_symm_eq, Iso.trans_assoc]

section Cells

variable {A : TwoVect.{u, u, u + 1} k} {m : V.monoidal.tensorObj A A ⟶ A}

/-- The component at a pure tensor of the associator cell read through the inverse of the
associativity equivalence, given that of the associator cell. -/
theorem appIso_assocInv_pure
    (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m) {x y z : Ob A}
    {X : (linFunctor m).obj (V.box.pure ((linFunctor m).obj (V.box.pure x y)) z) ≅
      (linFunctor m).obj (V.box.pure x ((linFunctor m).obj (V.box.pure y z)))}
    (hX : appIso α (V.box.pure (V.box.pure x y) z) =
      (linFunctor m).mapIso (V.box.mapPure m (𝟙 A) (V.box.pure x y) z) ≪≫ X ≪≫
        ((linFunctor m).mapIso
          ((linFunctor (V.monoidal.tensorHom (𝟙 A) m)).mapIso (V.assocPure x y z) ≪≫
            V.box.mapPure (𝟙 A) m x (V.box.pure y z))).symm) :
    appIso (Pseudomonoid.assocInv m α) (V.box.pure x (V.box.pure y z)) =
      (linFunctor m).mapIso (V.box.mapPure (𝟙 A) m x (V.box.pure y z)) ≪≫
        X.symm ≪≫
        ((linFunctor m).mapIso ((linFunctor (V.monoidal.tensorHom m (𝟙 A))).mapIso
            (transpose (V.monoidal.assocUnitIso _ _ _) (V.assocPure x y z)) ≪≫
          V.box.mapPure m (𝟙 A) (V.box.pure x y) z)).symm := by
  let G := V.monoidal.tensorHom (𝟙 A) m ≫ m
  rw [Pseudomonoid.assocInv, appIso_trans, appIso_trans, appIso_trans,
    show appIso (λ_ G).symm (V.box.pure x (V.box.pure y z)) = Iso.refl _ from rfl,
    show appIso (whiskerRightIso (V.monoidal.assocCounitIso A A A).symm G)
        (V.box.pure x (V.box.pure y z)) =
      (linFunctor G).mapIso (appIso (V.monoidal.assocCounitIso A A A)
        (V.box.pure x (V.box.pure y z))).symm from Iso.ext rfl,
    show appIso (whiskerLeftIso (V.monoidal.assocInvApp A A A) α.symm)
        (V.box.pure x (V.box.pure y z)) =
      (appIso α ((linFunctor (V.monoidal.assocInvApp A A A)).obj
        (V.box.pure x (V.box.pure y z)))).symm from Iso.ext rfl,
    appIso_of_iso α (transpose (V.monoidal.assocUnitIso _ _ _) (V.assocPure x y z)),
    appIso_assocCounitIso_pure, appIso_associator, hX]
  simp only [G, linFunctor_comp_obj, linFunctor_comp_mapIso, Functor.mapIso_trans,
    Functor.mapIso_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  erw [Iso.refl_trans, Iso.refl_trans, Iso.symm_self_id_assoc, Iso.symm_self_id_assoc]

end Cells

/-- The counit of the braiding at the value of the braiding cancels the unit. -/
theorem cellApp_bCounitIso_bApp (p : Ob (V.monoidal.tensorObj C D)) :
    (linFunctor (V.symmetric.braiding.bApp C D)).map
        (cellApp (braidUnitIso V.symmetric.braiding C D).hom p) ≫
      cellApp (V.symmetric.braiding.bCounitIso C D).hom
        ((linFunctor (V.symmetric.braiding.bApp C D)).obj p) = 𝟙 _ := by
  have h := congrArg (fun t => cellApp t p)
    (V.symmetric.braiding.bAdjunction C D).left_triangle
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom,
    Iso.refl_hom, whiskerRightIso_hom, cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight,
    cellApp_associator_hom, cellApp_id, cellApp_leftUnitor_hom, cellApp_rightUnitor_inv,
    linFunctor_comp_obj, linFunctor_id_obj, Category.comp_id, Category.id_comp,
    CategoryTheory.Functor.map_id] at h
  exact h

end Completed

end FurtherTheorems.CauchyTarget
