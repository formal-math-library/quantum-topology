/-
The 2-unitors of the completed product and the unit axioms.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Unitors
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric.UnitLaws

/-!
# The 2-unitors of the completed product

The three triangles of reassociations and unitors commute on pure tensors, so the 2-unitors have
identities as components there and satisfy the two unit axioms.
-/

universe u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
-- the structure cells of a coherence axiom are found to be identities by instance search
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 400000

namespace HandleCalculus.CompletedTensor.Completed

variable {k : Type u} [Field k]

section Normal

variable {A A' B B' : TwoVect.{u, u, u + 1} k}

theorem tensorUnit_unit : (tensorUnit.{u} k).unit = unitCat k := rfl

theorem tensorUnit_lApp : (tensorUnit k).lApp A = leftHom A := rfl

theorem tensorUnit_rApp : (tensorUnit k).rApp A = rightHom A := rfl

theorem tensorUnit_lNat (f : A ⟶ A') : (tensorUnit k).lNat f = leftNatIso f := rfl

theorem tensorUnit_rNat (f : A ⟶ A') : (tensorUnit k).rNat f = rightNatIso f := rfl

end Normal

variable (A B : TwoVect.{u, u, u + 1} k)

/-- All pure tensors `(1 ⊠ x) ⊠ y`. -/
noncomputable abbrev pureLeft₂ :
    (Ob A) × (Ob B) ⥤ (Ob (prodObj (prodObj (unitCat k) A) B)) :=
  tens (tens ((Functor.const ((Ob A) × (Ob B))).obj (one k))
      (CategoryTheory.Prod.fst (Ob A) (Ob B)))
    (CategoryTheory.Prod.snd (Ob A) (Ob B))

/-- All pure tensors `(x ⊠ 1) ⊠ y`. -/
noncomputable abbrev pureMiddle₂ :
    (Ob A) × (Ob B) ⥤ (Ob (prodObj (prodObj A (unitCat k)) B)) :=
  tens (tens (CategoryTheory.Prod.fst (Ob A) (Ob B))
      ((Functor.const ((Ob A) × (Ob B))).obj (one k)))
    (CategoryTheory.Prod.snd (Ob A) (Ob B))

/-- All pure tensors `(x ⊠ y) ⊠ 1`. -/
noncomputable abbrev pureRight₂ :
    (Ob A) × (Ob B) ⥤ (Ob (prodObj (prodObj A B) (unitCat k))) :=
  tens (pure₂ A B) ((Functor.const ((Ob A) × (Ob B))).obj (one k))

theorem denseLeft₂ : IsLinearDense k (pureLeft₂ A B) :=
  isLinearDense_prod (C := (prodObj (unitCat k) A)) (D := B)
    (denseLeft A) IsLinearDense.id

theorem denseMiddle₂ : IsLinearDense k (pureMiddle₂ A B) :=
  isLinearDense_prod (C := (prodObj A (unitCat k))) (D := B)
    (denseRight A) IsLinearDense.id

theorem denseRight₂ : IsLinearDense k (pureRight₂ A B) :=
  (dense₂ (C := A) (D := B)).comp (L := linFunctor (rightInvHom (prodObj A B)))
    (denseRight (prodObj A B))

/-- The component of the left 2-unitor. -/
noncomputable def leftTriangle :
    assocHom (unitCat k) A B ≫ leftHom (prodObj A B) ≅ tensorHom (leftHom A) (𝟙 B) :=
  pureIso (denseLeft₂ A B) _ _

/-- The component of the middle 2-unitor. -/
noncomputable def middleTriangle :
    assocHom A (unitCat k) B ≫ tensorHom (𝟙 A) (leftHom B) ≅ tensorHom (rightHom A) (𝟙 B) :=
  pureIso (denseMiddle₂ A B) _ _

/-- The component of the right 2-unitor. -/
noncomputable def rightTriangle :
    assocHom A B (unitCat k) ≫ tensorHom (𝟙 A) (rightHom B) ≅ rightHom (prodObj A B) :=
  pureIso (denseRight₂ A B) _ _

variable {A B} {I : Type (u + 1)} [Category.{u} I] (P : I ⥤ (Ob A)) (Q : I ⥤ (Ob B))

instance eqAlong_leftTriangle :
    EqAlong (tens (tens ((Functor.const I).obj (one k)) P) Q) (leftTriangle A B).hom := ⟨fun i =>
  cellApp_pureIso (denseLeft₂ A B) _ _ (P.obj i, Q.obj i)⟩

instance eqAlong_middleTriangle :
    EqAlong (tens (tens P ((Functor.const I).obj (one k))) Q) (middleTriangle A B).hom := ⟨fun i =>
  cellApp_pureIso (denseMiddle₂ A B) _ _ (P.obj i, Q.obj i)⟩

instance eqAlong_rightTriangle :
    EqAlong (tens (tens P Q) ((Functor.const I).obj (one k))) (rightTriangle A B).hom := ⟨fun i =>
  cellApp_pureIso (denseRight₂ A B) _ _ (P.obj i, Q.obj i)⟩

variable {A' B' : TwoVect.{u, u, u + 1} k} (f : A ⟶ A') (g : B ⟶ B')


theorem leftTriangle_naturality :
    (assocData k).tensorHom ((assocData k).tensorHom (𝟙 (tensorUnit k).unit) f) g ◁
          (leftTriangle A' B').hom ≫
        ((assocData k).tensorNat ((tensorUnit k).lNat f) (idNat g)).hom =
      (pasteNat ((assocData k).assocNat (𝟙 (tensorUnit k).unit) f g)
          ((tensorUnit k).lNat ((assocData k).tensorHom f g))).hom ≫
        (leftTriangle A B).hom ▷ (assocData k).tensorHom f g := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    tensorUnit_unit, tensorUnit_lApp, tensorUnit_lNat]
  refine EqAlong.ext (denseLeft₂ A B) ?_ ?_ <;>
    infer_instance

theorem middleTriangle_naturality :
    (assocData k).tensorHom ((assocData k).tensorHom f (𝟙 (tensorUnit k).unit)) g ◁
          (middleTriangle A' B').hom ≫
        ((assocData k).tensorNat ((tensorUnit k).rNat f) (idNat g)).hom =
      (pasteNat ((assocData k).assocNat f (𝟙 (tensorUnit k).unit) g)
          ((assocData k).tensorNat (idNat f) ((tensorUnit k).lNat g))).hom ≫
        (middleTriangle A B).hom ▷ (assocData k).tensorHom f g := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    tensorUnit_unit, tensorUnit_lApp, tensorUnit_rApp, tensorUnit_lNat, tensorUnit_rNat]
  refine EqAlong.ext (denseMiddle₂ A B) ?_ ?_ <;>
    infer_instance

theorem rightTriangle_naturality :
    (assocData k).tensorHom ((assocData k).tensorHom f g) (𝟙 (tensorUnit k).unit) ◁
          (rightTriangle A' B').hom ≫
        ((tensorUnit k).rNat ((assocData k).tensorHom f g)).hom =
      (pasteNat ((assocData k).assocNat f g (𝟙 (tensorUnit k).unit))
          ((assocData k).tensorNat (idNat f) ((tensorUnit k).rNat g))).hom ≫
        (rightTriangle A B).hom ▷ (assocData k).tensorHom f g := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    tensorUnit_unit, tensorUnit_rApp, tensorUnit_rNat]
  refine EqAlong.ext (denseRight₂ A B) ?_ ?_ <;>
    infer_instance

variable (k) in
/-- The 2-unitors of the completed product. -/
noncomputable def twoUnitors : TwoUnitors (tensorUnit.{u} k) :=
  TwoUnitors.ofInverse
    (leftApp := leftTriangle)
    (left_naturality := leftTriangle_naturality)
    (middleApp := middleTriangle)
    (middle_naturality := middleTriangle_naturality)
    (rightApp := rightTriangle)
    (right_naturality := rightTriangle_naturality)

instance eqAlong_tensorator {a a' a'' b b' b'' : TwoVect.{u, u, u + 1} k} (h : a ⟶ a')
    (h' : a' ⟶ a'') (l : b ⟶ b') (l' : b' ⟶ b'') (P : I ⥤ (Ob a)) (Q : I ⥤ (Ob b)) :
    EqAlong (tens P Q) (tensorator (tensor k) h h' l l').hom :=
  (eqAlong_tensorComp h h' l l' P Q).inv


theorem dense_prod₃ {k : Type u} [Field k] {J : Type (u + 1)} [Category.{u} J]
    {A B C D : TwoVect.{u, u, u + 1} k} {P : J ⥤ (Ob A)} {Q : J ⥤ (Ob B)}
    {R : J ⥤ (Ob C)} (h : IsLinearDense k (tens (tens P Q) R)) :
    IsLinearDense k (tens (tens (tens (CategoryTheory.Prod.fst J (Ob D) ⋙ P)
        (CategoryTheory.Prod.fst J (Ob D) ⋙ Q)) (CategoryTheory.Prod.fst J (Ob D) ⋙ R))
      (CategoryTheory.Prod.snd J (Ob D))) :=
  isLinearDense_prod (C := (prodObj (prodObj A B) C)) (D := D) h
    IsLinearDense.id

/-- All pure tensors `((x ⊠ 1) ⊠ z) ⊠ t`. -/
noncomputable abbrev pureMiddle₃ (A C D : TwoVect.{u, u, u + 1} k) :
    ((Ob A) × (Ob C)) × (Ob D) ⥤
      (Ob (prodObj (prodObj (prodObj A (unitCat k)) C) D)) :=
  tens (tens (tens
        (CategoryTheory.Prod.fst ((Ob A) × (Ob C)) (Ob D) ⋙
          CategoryTheory.Prod.fst (Ob A) (Ob C))
        ((Functor.const (((Ob A) × (Ob C)) × (Ob D))).obj (one k)))
      (CategoryTheory.Prod.fst ((Ob A) × (Ob C)) (Ob D) ⋙
        CategoryTheory.Prod.snd (Ob A) (Ob C)))
    (CategoryTheory.Prod.snd ((Ob A) × (Ob C)) (Ob D))

/-- All pure tensors `((x ⊠ y) ⊠ 1) ⊠ t`. -/
noncomputable abbrev pureRight₃ (A B D : TwoVect.{u, u, u + 1} k) :
    ((Ob A) × (Ob B)) × (Ob D) ⥤
      (Ob (prodObj (prodObj (prodObj A B) (unitCat k)) D)) :=
  tens (tens (tens
        (CategoryTheory.Prod.fst ((Ob A) × (Ob B)) (Ob D) ⋙
          CategoryTheory.Prod.fst (Ob A) (Ob B))
        (CategoryTheory.Prod.fst ((Ob A) × (Ob B)) (Ob D) ⋙
          CategoryTheory.Prod.snd (Ob A) (Ob B)))
      ((Functor.const (((Ob A) × (Ob B)) × (Ob D))).obj (one k)))
    (CategoryTheory.Prod.snd ((Ob A) × (Ob B)) (Ob D))

theorem fst_comp_const {J : Type (u + 1)} [Category.{u} J] {D E : Type (u + 1)} [Category.{u} D]
    [Category.{u} E] (c : E) :
    CategoryTheory.Prod.fst J D ⋙ (Functor.const J).obj c = (Functor.const (J × D)).obj c :=
  rfl

theorem denseMiddle₃ (A C D : TwoVect.{u, u, u + 1} k) :
    IsLinearDense k (pureMiddle₃ A C D) :=
  by
    have h := dense_prod₃ (D := D) (denseMiddle₂ A C)
    rw [fst_comp_const] at h
    exact h

theorem denseRight₃ (A B D : TwoVect.{u, u, u + 1} k) :
    IsLinearDense k (pureRight₃ A B D) :=
  by
    have h := dense_prod₃ (D := D) (denseRight₂ A B)
    rw [fst_comp_const] at h
    exact h

theorem unitPrism₂ : (twoUnitors.{u} k).UnitPrism₂ pentagonator := by
  intro A C D
  dsimp only [twoUnitors, TwoUnitors.ofInverse_leftApp, TwoUnitors.ofInverse_middleApp,
    TwoUnitors.ofInverse_rightApp, pentagonator, assocData_tensorHom, assocData_tensorObj,
      tensor_map,
    tensor_obj, assocData_assocApp, assocData_assocNat, tensorUnit_unit, tensorUnit_lApp,
    tensorUnit_rApp, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (denseMiddle₃ A C D) ?_ ?_ <;>
    infer_instance

theorem unitPrism₃ : (twoUnitors.{u} k).UnitPrism₃ pentagonator := by
  intro A B D
  dsimp only [twoUnitors, TwoUnitors.ofInverse_leftApp, TwoUnitors.ofInverse_middleApp,
    TwoUnitors.ofInverse_rightApp, pentagonator, assocData_tensorHom, assocData_tensorObj,
      tensor_map,
    tensor_obj, assocData_assocApp, assocData_assocNat, tensorUnit_unit, tensorUnit_lApp,
    tensorUnit_rApp, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (denseRight₃ A B D) ?_ ?_ <;>
    infer_instance

/-- The 2-unitors satisfy the unit laws. -/
instance : Supplements.MonoidalUnitLaws (twoUnitors.{u} k) (twoUnitors k) pentagonator :=
  ⟨rfl, unitPrism₂, unitPrism₃⟩

variable (k) in
/-- The monoidal structure given by the completed product. -/
noncomputable def monoidalBicategory :
    MonoidalBicategory (TwoVect.{u, u, u + 1} k) where
  toTensorAssociator := assocData k
  pentagonator := pentagonator
  associahedron := pentagonator_associahedron
  tensorUnit := tensorUnit k
  twoUnitors := twoUnitors k
  unitPrism₂ := unitPrism₂
  unitPrism₃ := unitPrism₃

end HandleCalculus.CompletedTensor.Completed
