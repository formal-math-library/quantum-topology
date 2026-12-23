import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.LeftUnitEnds

/-!
# Monoidal homomorphisms preceded by the identity

A monoidal homomorphism preceded by the identity is equivalent to itself, by a monoidal
transformation with identities as components.

* `CategoryTheory.Bicategory.MonoidalHomomorphismData.leftUnit`: the transformation.
* `isMonoidalTransformation_leftUnit`: it is monoidal.
* `unitsAlong_leftUnit`: corresponding squares of endomorphisms of the units.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open SymBicatGeneral (idMTD idTensorMod)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Core

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]

/-- A square pasted with the image of an identity square. -/
theorem core_paste_map_id (K : B ⥤ᵖ C) {a b : B} {p q : C} {v : a ⟶ b} {u : p ⟶ q}
    {y : p ⟶ K.obj a} {y' : q ⟶ K.obj b} (σ : u ≫ y' ≅ y ≫ K.map v) :
    SquareComm (pasteNat σ (K.mapSquare (idNat v))) σ
      (whiskerLeftIso y (K.mapId a) ≪≫ ρ_ y).hom (whiskerLeftIso y' (K.mapId b) ≪≫ ρ_ y').hom := by
  have e (b : B) : (K.map₂Iso (Iso.refl (𝟙 b)) ≪≫ K.mapId b).hom = (K.mapId b).hom := by
    change K.map₂ (𝟙 _) ≫ _ = _
    rw [PrelaxFunctor.map₂_id, Category.id_comp]
  have h := mapSquare_squareComm_idNat K (c := Iso.refl _) (c' := Iso.refl _)
    (SquareComm.refl (idNat v))
  rw [e, e] at h
  exact (h.whiskerLeft σ).comp (SquareComm.rightUnitor_hom σ)

/-- A square pasted with the image of an identity square and an identity. -/
theorem core_paste_map_id_id (K : B ⥤ᵖ C) {a b : B} {p q : C} {v : a ⟶ b} {u : p ⟶ q}
    {y : p ⟶ K.obj a} {y' : q ⟶ K.obj b} (σ : u ≫ y' ≅ y ≫ K.map v) :
    SquareComm (pasteNat (pasteNat σ (K.mapSquare (idNat v))) (idNat (K.map v))) σ
      (whiskerRightIso (whiskerLeftIso y (K.mapId a) ≪≫ ρ_ y) (𝟙 _) ≪≫ ρ_ y).hom
      (whiskerRightIso (whiskerLeftIso y' (K.mapId b) ≪≫ ρ_ y') (𝟙 _) ≪≫ ρ_ y').hom :=
  ((core_paste_map_id K σ).whiskerRight _).comp (SquareComm.rightUnitor_hom σ)

end Core

namespace MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  (H : MonoidalHomomorphismData U U')

/-- The tensor squares of a homomorphism preceded by the identity. -/
theorem tensorComparisonNat_idComp {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    SquareComm (tensorComparisonNat H.idComp.χ.hom f g) (tensorComparisonNat H.χ.hom f g)
      (H.removeMapId (H.χApp A B)).hom (H.removeMapId (H.χApp A' B')).hom :=
  core_paste_map_id H.toPseudofunctor (tensorComparisonNat H.χ.hom f g)

/-- The underlying transformation from a homomorphism preceded by the identity. -/
def idCompTrans : H.idComp.toPseudofunctor ⟶ H.toPseudofunctor where
  app a := 𝟙 (H.obj a)
  naturality f := idNat (H.map f)
  naturality_naturality η :=
    (Pseudofunctor.StrongTrans.id H.toPseudofunctor).naturality_naturality η
  naturality_id a := by
    have e := (Pseudofunctor.StrongTrans.id H.toPseudofunctor).naturality_id a
    change _ = (H.map₂ (𝟙 _) ≫ (H.mapId a).hom) ▷ _ ≫ _
    rw [PrelaxFunctor.map₂_id, Category.id_comp]
    exact e
  naturality_comp f g := by
    have e := (Pseudofunctor.StrongTrans.id H.toPseudofunctor).naturality_comp f g
    change _ = (H.map₂ (𝟙 _) ≫ (H.mapComp f g).hom) ▷ _ ≫ _
    rw [PrelaxFunctor.map₂_id, Category.id_comp]
    exact e

/-- A homomorphism preceded by the identity is equivalent to the homomorphism. -/
def leftUnit : MonoidalTransformationData H.idComp H where
  toStrongTrans := H.idCompTrans
  tensorMod A B := idTensorMod H A B ≪≫ whiskerRightIso (H.removeMapId (H.χApp A B)).symm _
  tensorMod_naturality {A B A' B'} f g := by
    have h₁ : SquareComm _ _ _ _ := (idMTD H).tensorMod_naturality f g
    have h₂ := (SquareComm.inv _ _ (H.tensorComparisonNat_idComp f g)).whiskerRight
      (idNat (H.map (S.tensorHom f g)))
    exact h₁.comp h₂
  unitMod := whiskerRightIso (H.removeMapId H.ι.hom) _ ≪≫ ρ_ H.ι.hom

/-- The tensor cells are those of the identity transformation, up to an isomorphism. -/
theorem tensorMod_leftUnit (A B : M) :
    SquareComm (H.leftUnit.tensorMod A B) ((idMTD H).tensorMod A B)
      (H.removeMapId (H.χApp A B)).hom (𝟙 (H.χApp A B)) :=
  core_remove (idTensorMod H A B) (H.removeMapId (H.χApp A B))

/-- The unit cell is that of the identity transformation, up to an isomorphism. -/
theorem unitMod_leftUnit :
    SquareComm (H.leftUnit.unitMod ≪≫ (λ_ _).symm).symm ((idMTD H).unitMod ≪≫ (λ_ _).symm).symm
      (H.removeMapId H.ι.hom).hom (𝟙 H.ι.hom) :=
  core_remove_unit (H.removeMapId H.ι.hom)

/-- The faces of the cubes of a monoidal transformation are those of the identity transformation, up
to isomorphisms at their ends. -/
theorem face_leftUnit {P Q P' Q' : M'} {u₁ : P ⟶ P'} {u₂ : Q ⟶ Q'} {A B : M}
    {Z₁ Y₁ : P ⟶ H.obj A} {Z₂ Y₂ : Q ⟶ H.obj B}
    {Y₁' : P' ⟶ H.obj A} {Y₂' : Q' ⟶ H.obj B} {f₁ : Z₁ ≅ Y₁} {f₂ : Z₂ ≅ Y₂}
    {σ₁ : u₁ ≫ Y₁' ≅ Z₁ ≫ 𝟙 _} {τ₁ : u₁ ≫ Y₁' ≅ Y₁ ≫ 𝟙 _} {σ₂ : u₂ ≫ Y₂' ≅ Z₂ ≫ 𝟙 _}
    {τ₂ : u₂ ≫ Y₂' ≅ Y₂ ≫ 𝟙 _} (h₁ : SquareComm σ₁ τ₁ f₁.hom (𝟙 Y₁'))
    (h₂ : SquareComm σ₂ τ₂ f₂.hom (𝟙 Y₂')) :
    SquareComm (pasteNat (S'.tensorNat σ₁ σ₂) (H.leftUnit.tensorMod A B))
      (pasteNat (S'.tensorNat τ₁ τ₂) ((idMTD H).tensorMod A B)) (H.idCompEnd f₁ f₂).hom
      (Iso.refl (H.tensorEnd Y₁' Y₂')).hom := by
  have h := ((S'.tensorNat_squareComm h₁ h₂).whiskerRight (H.leftUnit.tensorMod A B)).comp
    ((H.tensorMod_leftUnit A B).whiskerLeft (S'.tensorNat τ₁ τ₂))
  have e : S'.tensor.map₂ (𝟙 Y₁' ×ₘ 𝟙 Y₂') ▷ H.χApp A B ≫ S'.tensorHom Y₁' Y₂' ◁ 𝟙 (H.χApp A B) =
      𝟙 (H.tensorEnd Y₁' Y₂') := by
    have e' : S'.tensor.map₂ (𝟙 Y₁' ×ₘ 𝟙 Y₂') = 𝟙 (S'.tensorHom Y₁' Y₂') := S'.tensor.map₂_id _
    rw [e', id_whiskerRight, whiskerLeft_id, Category.comp_id]
  exact Eq.mp (congrArg (SquareComm _ _ _) e) h

/-- The transformation is monoidal. -/
theorem isMonoidalTransformation_leftUnit : H.leftUnit.IsMonoidalTransformation := by
  refine ⟨H.leftUnit.mbta1_iff_assocCube.2 fun A B C => ?_,
    H.leftUnit.mbta2_iff_leftUnitCube.2 fun A => ?_,
    H.leftUnit.mbta3_iff_rightUnitCube.2 fun A => ?_⟩
  · have hR := H.face_leftUnit (f₁ := Iso.refl _) (SquareComm.refl (idNat (𝟙 (H.obj A))))
      (H.tensorMod_leftUnit B C)
    have hL := H.face_leftUnit (f₂ := Iso.refl _) (H.tensorMod_leftUnit A B)
      (SquareComm.refl (idNat (𝟙 (H.obj C))))
    exact SquareComm.congr_cube (eR := (H.idCompEnd (Iso.refl _) (H.removeMapId _)).symm)
      (eL := (H.idCompEnd (H.removeMapId _) (Iso.refl _)).symm) (eR' := Iso.refl _)
      (eL' := Iso.refl _)
      ((idMTD H).mbta1_iff_assocCube.1 (SymBicatGeneral.idMTD_mbta1 H) A B C)
      (SquareComm.inv _ _ hR) (SquareComm.inv _ _ hL) (SquareComm.inv _ _ (H.ωSquare_idComp A B C))
      (SquareComm.refl _)
  · have h := H.face_leftUnit (f₂ := Iso.refl _) H.unitMod_leftUnit
      (SquareComm.refl (idNat (𝟙 (H.obj A))).symm.symm)
    have h' := (idMTD H).mbta2_iff_leftUnitCube.1 (SymBicatGeneral.idMTD_mbta2 H) A
    unfold SymBicatGeneral.unitSquareL at h' ⊢
    rw [TensorAssociator.tensorNat_symm] at h' ⊢
    exact SquareComm.congr_cube (eR := Iso.refl _) (eR' := Iso.refl _)
      (eL := (H.idCompEnd (H.removeMapId _) (Iso.refl _)).symm) (eL' := Iso.refl _) h'
      (SquareComm.refl _) (SquareComm.inv _ _ h)
      (SquareComm.inv _ _ (H.γSquare_idComp A)) (SquareComm.refl _)
  · have h := H.face_leftUnit (f₁ := Iso.refl _)
      (SquareComm.refl (idNat (𝟙 (H.obj A))).symm.symm) H.unitMod_leftUnit
    have h' := (idMTD H).mbta3_iff_rightUnitCube.1 (SymBicatGeneral.idMTD_mbta3 H) A
    unfold SymBicatGeneral.unitSquareR at h' ⊢
    rw [TensorAssociator.tensorNat_symm] at h' ⊢
    exact SquareComm.congr_cube (eR := Iso.refl _) (eR' := Iso.refl _)
      (eL := (H.idCompEnd (Iso.refl _) (H.removeMapId _)).symm) (eL' := Iso.refl _) h'
      (SquareComm.refl _) (SquareComm.inv _ _ h)
      (SquareComm.inv _ _ (H.δEndSquare_idComp A)) (SquareComm.refl _)

/-- Squares correspond to their pastings with images of identities. -/
theorem unitsAlong_leftUnit {z : U.unit ⟶ U.unit} {z' : U'.unit ⟶ U'.unit}
    (s : z' ≫ H.ι.hom ≅ H.ι.hom ≫ H.map z) :
    H.leftUnit.UnitsAlong (pasteNat s (H.mapSquare (idNat z))) s :=
  core_paste_map_id_id H.toPseudofunctor s

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
