import Canon.Lemmas.Bicategory.UnitsAlong
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.RightUnitEnds

/-!
# Monoidal homomorphisms followed by the identity

A monoidal homomorphism followed by the identity is equivalent to itself, by a monoidal
transformation with identities as components.

* `CategoryTheory.Bicategory.MonoidalHomomorphismData.rightUnit`: the transformation.
* `isMonoidalTransformation_rightUnit`: it is monoidal.
* `unitsAlong_rightUnit`: corresponding squares of endomorphisms of the units.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open SymBicatGeneral (idMTD idTensorMod)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Core

variable {C : Type*} [Bicategory C] {a b a' b' : C} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b}
  {x' : a' ⟶ b'}

/-- A square pasted with an identity, cell by cell. -/
theorem core_paste_id (σ : u ≫ x' ≅ x ≫ v) :
    u ◁ (λ_ x').hom ≫ σ.hom = ((α_ _ _ _).inv ≫ ((ρ_ u).hom ≫ (λ_ u).inv) ▷ x' ≫
      (α_ _ _ _).hom ≫ 𝟙 a ◁ (𝟙 _ ≫ σ.hom ≫ 𝟙 _) ≫ (α_ _ _ _).inv) ≫ (λ_ x).hom ▷ v := by
  rw [Category.comp_id, Category.id_comp]
  have h := SquareComm.leftUnitor_hom σ
  unfold SquareComm at h
  rw [h]
  simp [pasteNat, idNat]

/-- A square with an isomorphism removed from an end. -/
theorem core_remove {y : a ⟶ b} (σ : u ≫ x' ≅ x ≫ v) (q : y ≅ x) :
    SquareComm (σ ≪≫ whiskerRightIso q.symm v) σ q.hom (𝟙 x') := by
  simp [SquareComm]

/-- A unit square with an isomorphism removed from an end. -/
theorem core_remove_unit {x y : a ⟶ b} (q : y ≅ x) :
    SquareComm ((whiskerRightIso q (𝟙 b) ≪≫ ρ_ x) ≪≫ (λ_ x).symm).symm
      (ρ_ x ≪≫ (λ_ x).symm).symm q.hom (𝟙 x) := by
  simp [SquareComm]

/-- The identity carries a square to itself. -/
theorem mapSquare_id (σ : u ≫ x' ≅ x ≫ v) : (Pseudofunctor.id C).mapSquare σ = σ := by
  ext
  change 𝟙 _ ≫ σ.hom ≫ 𝟙 _ = _
  simp

/-- A square pasted with identities on both sides. -/
theorem core_paste_id_id (σ : u ≫ x' ≅ x ≫ v) :
    SquareComm (pasteNat (pasteNat (idNat u) ((Pseudofunctor.id C).mapSquare σ)) (idNat v)) σ
      (whiskerRightIso (λ_ x) (𝟙 b) ≪≫ ρ_ x).hom (whiskerRightIso (λ_ x') (𝟙 b') ≪≫ ρ_ x').hom :=
  (congrArg (fun s : u ≫ x' ≅ x ≫ v => SquareComm (pasteNat (pasteNat (idNat u) s) (idNat v)) σ
    (whiskerRightIso (λ_ x) (𝟙 b) ≪≫ ρ_ x).hom (whiskerRightIso (λ_ x') (𝟙 b') ≪≫ ρ_ x').hom)
    (mapSquare_id σ)).mpr <|
    ((SquareComm.leftUnitor_hom σ).whiskerRight _).comp (SquareComm.rightUnitor_hom σ)

end Core

namespace MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  (H : MonoidalHomomorphismData U U')

/-- The tensor squares of a homomorphism followed by the identity. -/
theorem tensorComparisonNat_compId {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    SquareComm (tensorComparisonNat H.compId.χ.hom f g) (tensorComparisonNat H.χ.hom f g)
      (λ_ (H.χApp A B)).hom (λ_ (H.χApp A' B')).hom :=
  core_paste_id (tensorComparisonNat H.χ.hom f g)

/-- The underlying transformation from a homomorphism followed by the identity. -/
def compIdTrans : H.compId.toPseudofunctor ⟶ H.toPseudofunctor where
  app a := 𝟙 (H.obj a)
  naturality f := idNat (H.map f)
  naturality_naturality η :=
    (Pseudofunctor.StrongTrans.id H.toPseudofunctor).naturality_naturality η
  naturality_id a := by
    have e := (Pseudofunctor.StrongTrans.id H.toPseudofunctor).naturality_id a
    change _ = ((H.mapId a).hom ≫ 𝟙 _) ▷ _ ≫ _
    rw [Category.comp_id]
    exact e
  naturality_comp f g := by
    have e := (Pseudofunctor.StrongTrans.id H.toPseudofunctor).naturality_comp f g
    change _ = ((H.mapComp f g).hom ≫ 𝟙 _) ▷ _ ≫ _
    rw [Category.comp_id]
    exact e

/-- The tensor cells. -/
abbrev compIdTensorMod (A B : M) :
    S'.tensorHom (𝟙 (H.obj A)) (𝟙 (H.obj B)) ≫ H.χApp A B ≅
      H.compId.χApp A B ≫ 𝟙 (H.obj (S.tensorObj A B)) :=
  idTensorMod H A B ≪≫ whiskerRightIso (λ_ (H.χApp A B)).symm _

/-- A homomorphism followed by the identity is equivalent to the homomorphism. -/
def rightUnit : MonoidalTransformationData H.compId H where
  toStrongTrans := H.compIdTrans
  tensorMod := H.compIdTensorMod
  tensorMod_naturality {A B A' B'} f g := by
    have h₁ : SquareComm _ _ _ _ := (idMTD H).tensorMod_naturality f g
    have h₂ := (SquareComm.inv _ _ (H.tensorComparisonNat_compId f g)).whiskerRight
      (idNat (H.map (S.tensorHom f g)))
    exact h₁.comp h₂
  unitMod := whiskerRightIso (λ_ H.ι.hom) _ ≪≫ ρ_ H.ι.hom

/-- The tensor cells are those of the identity transformation, up to an isomorphism. -/
theorem tensorMod_rightUnit (A B : M) :
    SquareComm (H.rightUnit.tensorMod A B) ((idMTD H).tensorMod A B) (λ_ (H.χApp A B)).hom
      (𝟙 (H.χApp A B)) :=
  core_remove (idTensorMod H A B) (λ_ (H.χApp A B))

/-- The unit cell is that of the identity transformation, up to an isomorphism. -/
theorem unitMod_rightUnit :
    SquareComm (H.rightUnit.unitMod ≪≫ (λ_ _).symm).symm ((idMTD H).unitMod ≪≫ (λ_ _).symm).symm
      (λ_ H.ι.hom).hom (𝟙 H.ι.hom) :=
  core_remove_unit (λ_ H.ι.hom)

/-- The faces of the cubes of a monoidal transformation are those of the identity transformation, up
to isomorphisms at their ends. -/
theorem face_rightUnit {P Q P' Q' : M'} {u₁ : P ⟶ P'} {u₂ : Q ⟶ Q'} {A B : M}
    {Z₁ Y₁ : P ⟶ H.obj A} {Z₂ Y₂ : Q ⟶ H.obj B}
    {Y₁' : P' ⟶ H.obj A} {Y₂' : Q' ⟶ H.obj B} {f₁ : Z₁ ≅ Y₁} {f₂ : Z₂ ≅ Y₂}
    {σ₁ : u₁ ≫ Y₁' ≅ Z₁ ≫ 𝟙 _} {τ₁ : u₁ ≫ Y₁' ≅ Y₁ ≫ 𝟙 _} {σ₂ : u₂ ≫ Y₂' ≅ Z₂ ≫ 𝟙 _}
    {τ₂ : u₂ ≫ Y₂' ≅ Y₂ ≫ 𝟙 _} (h₁ : SquareComm σ₁ τ₁ f₁.hom (𝟙 Y₁'))
    (h₂ : SquareComm σ₂ τ₂ f₂.hom (𝟙 Y₂')) :
    SquareComm (pasteNat (S'.tensorNat σ₁ σ₂) (H.rightUnit.tensorMod A B))
      (pasteNat (S'.tensorNat τ₁ τ₂) ((idMTD H).tensorMod A B)) (H.compIdEnd f₁ f₂).hom
      (Iso.refl (H.tensorEnd Y₁' Y₂')).hom := by
  have h := ((S'.tensorNat_squareComm h₁ h₂).whiskerRight (H.rightUnit.tensorMod A B)).comp
    ((H.tensorMod_rightUnit A B).whiskerLeft (S'.tensorNat τ₁ τ₂))
  have e : S'.tensor.map₂ (𝟙 Y₁' ×ₘ 𝟙 Y₂') ▷ H.χApp A B ≫ S'.tensorHom Y₁' Y₂' ◁ 𝟙 (H.χApp A B) =
      𝟙 (H.tensorEnd Y₁' Y₂') := by
    have e' : S'.tensor.map₂ (𝟙 Y₁' ×ₘ 𝟙 Y₂') = 𝟙 (S'.tensorHom Y₁' Y₂') := S'.tensor.map₂_id _
    rw [e', id_whiskerRight, whiskerLeft_id, Category.comp_id]
  exact Eq.mp (congrArg (SquareComm _ _ _) e) h

/-- The transformation is monoidal. -/
theorem isMonoidalTransformation_rightUnit : H.rightUnit.IsMonoidalTransformation := by
  refine ⟨H.rightUnit.mbta1_iff_assocCube.2 fun A B C => ?_,
    H.rightUnit.mbta2_iff_leftUnitCube.2 fun A => ?_,
    H.rightUnit.mbta3_iff_rightUnitCube.2 fun A => ?_⟩
  · have hR := H.face_rightUnit (f₁ := Iso.refl _) (SquareComm.refl (idNat (𝟙 (H.obj A))))
      (H.tensorMod_rightUnit B C)
    have hL := H.face_rightUnit (f₂ := Iso.refl _) (H.tensorMod_rightUnit A B)
      (SquareComm.refl (idNat (𝟙 (H.obj C))))
    exact SquareComm.congr_cube (eR := (H.compIdEnd (Iso.refl _) (λ_ _)).symm)
      (eL := (H.compIdEnd (λ_ _) (Iso.refl _)).symm) (eR' := Iso.refl _) (eL' := Iso.refl _)
      ((idMTD H).mbta1_iff_assocCube.1 (SymBicatGeneral.idMTD_mbta1 H) A B C)
      (SquareComm.inv _ _ hR) (SquareComm.inv _ _ hL) (SquareComm.inv _ _ (H.ωSquare_compId A B C))
      (SquareComm.refl _)
  · have h := H.face_rightUnit (f₂ := Iso.refl _) H.unitMod_rightUnit
      (SquareComm.refl (idNat (𝟙 (H.obj A))).symm.symm)
    have h' := (idMTD H).mbta2_iff_leftUnitCube.1 (SymBicatGeneral.idMTD_mbta2 H) A
    unfold SymBicatGeneral.unitSquareL at h' ⊢
    rw [TensorAssociator.tensorNat_symm] at h' ⊢
    exact SquareComm.congr_cube (eR := Iso.refl _) (eR' := Iso.refl _)
      (eL := (H.compIdEnd (λ_ _) (Iso.refl _)).symm) (eL' := Iso.refl _) h'
      (SquareComm.refl _) (SquareComm.inv _ _ h)
      (SquareComm.inv _ _ (H.γSquare_compId A)) (SquareComm.refl _)
  · have h := H.face_rightUnit (f₁ := Iso.refl _)
      (SquareComm.refl (idNat (𝟙 (H.obj A))).symm.symm) H.unitMod_rightUnit
    have h' := (idMTD H).mbta3_iff_rightUnitCube.1 (SymBicatGeneral.idMTD_mbta3 H) A
    unfold SymBicatGeneral.unitSquareR at h' ⊢
    rw [TensorAssociator.tensorNat_symm] at h' ⊢
    exact SquareComm.congr_cube (eR := Iso.refl _) (eR' := Iso.refl _)
      (eL := (H.compIdEnd (Iso.refl _) (λ_ _)).symm) (eL' := Iso.refl _) h'
      (SquareComm.refl _) (SquareComm.inv _ _ h)
      (SquareComm.inv _ _ (H.δEndSquare_compId A)) (SquareComm.refl _)

/-- Squares correspond to their pastings with identities. -/
theorem unitsAlong_rightUnit {z : U.unit ⟶ U.unit} {z' : U'.unit ⟶ U'.unit}
    (s : z' ≫ H.ι.hom ≅ H.ι.hom ≫ H.map z) :
    H.rightUnit.UnitsAlong
      (pasteNat (idNat z') ((SymBicatId.monoidalId U').toPseudofunctor.mapSquare s)) s :=
  core_paste_id_id s

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
