import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.RightUnit

/-!
# Ends of monoidal homomorphisms preceded by the identity

The associativity and unit squares of a monoidal homomorphism `H` preceded by the identity are those
of `H`, up to images of identities at their ends.

* `CategoryTheory.Bicategory.MonoidalHomomorphismData.ωSquare_idComp`, `γSquare_idComp` and
  `δEndSquare_idComp`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Core

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]

/-- The comparison of an end preceded by an identity, over plain cells. -/
theorem core_id_end {P Q R : C} {t z : P ⟶ Q} {f : Q ⟶ Q} (i : f ≅ 𝟙 Q) {χ : Q ⟶ R}
    {W g k : R ⟶ R} (m : W ≅ g ≫ k) (j : k ≅ 𝟙 R) (c : g ≅ 𝟙 R) (N : f ≫ χ ≅ χ ≫ g)
    (hN : N.hom ≫ χ ◁ c.hom = i.hom ▷ χ ≫ (λ_ χ).hom ≫ (ρ_ χ).inv) (T : t ≫ f ≅ z) (L : z ≅ t)
    (h : T.hom ≫ L.hom = t ◁ i.hom ≫ (ρ_ t).hom) :
    (whiskerLeftIso (t ≫ χ) m ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso t N.symm ≪≫ (α_ _ _ _).symm) k ≪≫
          α_ _ _ _ ≪≫ whiskerRightIso T (χ ≫ k)).hom ≫
        (whiskerRightIso L (χ ≫ k) ≪≫ whiskerLeftIso t (whiskerLeftIso χ j ≪≫ ρ_ χ)).hom =
      (t ≫ χ) ◁ (m.hom ≫ g ◁ j.hom ≫ (ρ_ g).hom ≫ c.hom) ≫ (ρ_ (t ≫ χ)).hom := by
  have hN' : N.inv ≫ i.hom ▷ χ ≫ (λ_ χ).hom = χ ◁ c.hom ≫ (ρ_ χ).hom := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hN]
    simp
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ (t ≫ χ) ◁ m.hom ⊗≫ t ◁ N.inv ▷ k ⊗≫ (T.hom ≫ L.hom) ▷ (χ ≫ k) ⊗≫
        t ◁ χ ◁ j.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (t ≫ χ) ◁ m.hom ⊗≫ t ◁ (N.inv ≫ i.hom ▷ χ ≫ (λ_ χ).hom) ▷ k ⊗≫
        t ◁ χ ◁ j.hom ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (t ≫ χ) ◁ m.hom ⊗≫ t ◁ χ ◁ (c.hom ▷ k ≫ 𝟙 R ◁ j.hom) ⊗≫ 𝟙 _ := by
      rw [hN']; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The image of a square that is an identity. -/
theorem mapSquare_squareComm_idNat (K : B ⥤ᵖ C) {a b : B} {u : a ⟶ b} {x : a ⟶ a} {x' : b ⟶ b}
    {κ : u ≫ x' ≅ x ≫ u} {c : x ≅ 𝟙 a} {c' : x' ≅ 𝟙 b}
    (hκ : SquareComm κ (idNat u) c.hom c'.hom) :
    SquareComm (K.mapSquare κ) (idNat (K.map u)) (K.map₂Iso c ≪≫ K.mapId a).hom
      (K.map₂Iso c' ≪≫ K.mapId b).hom := by
  have h := congrArg K.map₂ hκ
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right] at h
  unfold SquareComm
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
  have e : K.map₂ (idNat u).hom = (K.mapComp u (𝟙 b)).hom ≫ K.map u ◁ (K.mapId b).hom ≫
      (idNat (K.map u)).hom ≫ (K.mapId a).inv ▷ K.map u ≫ (K.mapComp (𝟙 a) u).inv := by
    simp only [idNat, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂_comp,
      Pseudofunctor.map₂_right_unitor]
    simp [Pseudofunctor.mapComp_id_left_inv]
  rw [e] at h
  rw [← cancel_epi (K.mapComp u x').hom, ← cancel_mono ((K.mapId a).inv ▷ K.map u ≫
    (K.mapComp (𝟙 a) u).inv)]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc] at h ⊢
  exact h

/-- A square pasted with the image of an identity is the square. -/
theorem squareComm_pasteNat_map_id (K : B ⥤ᵖ C) {a b : B} {p q : C} {v : a ⟶ b} {u : p ⟶ q}
    {x : a ⟶ a} {x' : b ⟶ b} {y z : p ⟶ K.obj a} {y' z' : q ⟶ K.obj b} {κ : v ≫ x' ≅ x ≫ v}
    {σ : u ≫ y' ≅ y ≫ K.map v} {τ : u ≫ z' ≅ z ≫ K.map v} {c : x ≅ 𝟙 a} {c' : x' ≅ 𝟙 b}
    {m : y ≫ K.map x ≅ z} {m' : y' ≫ K.map x' ≅ z'} {n : z ≅ y} {n' : z' ≅ y'}
    (hκ : SquareComm κ (idNat v) c.hom c'.hom)
    (h : SquareComm (pasteNat σ (K.mapSquare κ)) τ m.hom m'.hom)
    (hm : m.hom ≫ n.hom = y ◁ (K.map₂ c.hom ≫ (K.mapId a).hom) ≫ (ρ_ y).hom)
    (hm' : m'.hom ≫ n'.hom = y' ◁ (K.map₂ c'.hom ≫ (K.mapId b).hom) ≫ (ρ_ y').hom) :
    SquareComm τ σ n.hom n'.hom := by
  have h₂ := ((mapSquare_squareComm_idNat K hκ).whiskerLeft σ).comp (SquareComm.rightUnitor_hom σ)
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom] at h₂
  rw [← hm, ← hm'] at h₂
  exact SquareComm.of_comp_left h h₂

end Core

namespace MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  (H : MonoidalHomomorphismData U U')

/-- A homomorphism preceded by the identity. -/
abbrev idComp : MonoidalHomomorphismData U U' :=
  SymBicatComp.compMonoidal (SymBicatId.monoidalId U) H

/-- An image of an identity at the end of a 1-cell is removed. -/
abbrev removeMapId {P : M'} {A : M} (X : P ⟶ H.obj A) : X ≫ H.map (𝟙 A) ≅ X :=
  whiskerLeftIso X (H.mapId A) ≪≫ ρ_ X

/-- An image of an identity beside an identity. -/
theorem idEndIso_idComp (A : M) : (SymBicatId.monoidalId U).idEndIso H A ≪≫ Iso.refl _ =
    H.removeMapId (𝟙 (H.obj A)) := by
  change (λ_ (H.map (𝟙 A)) ≪≫ H.mapId A) ≪≫ Iso.refl _ = _
  ext
  simp

section Ends

variable {A B : M} {P Q : M'} {Z₁ Y₁ : P ⟶ H.obj A} {Z₂ Y₂ : Q ⟶ H.obj B}

/-- The comparison of the ends of the two homomorphisms. -/
abbrev idCompEnd (f₁ : Z₁ ≅ Y₁) (f₂ : Z₂ ≅ Y₂) : H.idComp.tensorEnd Z₁ Z₂ ≅ H.tensorEnd Y₁ Y₂ :=
  whiskerRightIso (S'.tensorHomIso f₁ f₂) _ ≪≫ whiskerLeftIso _ (H.removeMapId (H.χApp A B))

/-- The comparison of an end of a composite with the identity. -/
theorem compTensorEnd_idComp (e₁ : Y₁ ≫ H.map (𝟙 A) ≅ Z₁) (e₂ : Y₂ ≫ H.map (𝟙 B) ≅ Z₂)
    (f₁ : Z₁ ≅ Y₁) (f₂ : Z₂ ≅ Y₂) (h₁ : e₁ ≪≫ f₁ = H.removeMapId Y₁)
    (h₂ : e₂ ≪≫ f₂ = H.removeMapId Y₂) :
    (compTensorEnd (H := SymBicatId.monoidalId U) (K := H) (Y₁ := 𝟙 A) (Y₂ := 𝟙 B) e₁ e₂).hom ≫
        (H.idCompEnd f₁ f₂).hom =
      H.tensorEnd Y₁ Y₂ ◁ (H.map₂ (ρ_ _ ≪≫ S.tensorIdIso A B).hom ≫ (H.mapId _).hom) ≫
        (ρ_ _).hom := by
  have hN := H.χ.hom.naturality_id (A, B)
  have h := core_id_end (S'.tensorHomIso (H.mapId A) (H.mapId B) ≪≫ S'.tensorIdIso _ _)
    (H.mapComp (S.tensorHom (𝟙 A) (𝟙 B)) (𝟙 (S.tensorObj A B))) (H.mapId (S.tensorObj A B))
    (H.map₂Iso (S.tensorIdIso A B) ≪≫ H.mapId _) (tensorComparisonNat H.χ.hom (𝟙 A) (𝟙 B)) hN
    (tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso e₁ e₂) (S'.tensorHomIso f₁ f₂) (by
      have r := SymBicatGeneral.tensorator_rightUnitor S' Y₁ Y₂ (ρ_ Y₁) (ρ_ Y₂) rfl rfl
      have w := congrArg (· ≫ (S'.tensorHomIso (ρ_ Y₁) (ρ_ Y₂)).hom)
        (whiskerLeft_tensorator (S'' := S') Y₁ Y₂ (H.mapId A).hom (H.mapId B).hom)
      simp only [Category.assoc] at w
      rw [Iso.trans_hom, Iso.trans_hom, whiskerLeft_comp, Category.assoc, Category.assoc, ← r]
      refine Eq.trans ?_ w.symm
      congr 1
      exact (S'.tensor.map₂_comp _ _).symm.trans <| (congrArg S'.tensor.map₂ <|
        Prod.ext (congrArg Iso.hom h₁) (congrArg Iso.hom h₂)).trans (S'.tensor.map₂_comp _ _))
  refine h.trans ?_
  congr 2
  simp [Pseudofunctor.map₂_right_unitor]

end Ends

/-- The associativity squares of a homomorphism preceded by the identity. -/
theorem ωSquare_idComp (A B C : M) :
    SquareComm (H.idComp.ωSquare A B C) (H.ωSquare A B C)
      (H.idCompEnd (H.removeMapId (H.χApp A B)) (Iso.refl (𝟙 (H.obj C)))).hom
      (H.idCompEnd (Iso.refl (𝟙 (H.obj A))) (H.removeMapId (H.χApp B C))).hom := by
  refine squareComm_pasteNat_map_id H.toPseudofunctor
    (core_assoc_id (S.tensorIdIso _ _) (S.tensorIdIso _ _))
    ((SymBicatId.monoidalId U).compωSquare H A B C) ?_ ?_
  · rw [compEndLeft_eq]
    exact H.compTensorEnd_idComp _ _ _ _ (Iso.ext (Category.id_comp _)) (H.idEndIso_idComp _)
  · rw [compEndRight_eq]
    exact H.compTensorEnd_idComp _ _ _ _ (H.idEndIso_idComp _)
      (Iso.ext (Category.id_comp _))

/-- The left unit squares of a homomorphism preceded by the identity. -/
theorem γSquare_idComp (A : M) :
    SquareComm (H.idComp.γSquare A) (H.γSquare A)
      (H.idCompEnd (H.removeMapId H.ι.hom) (Iso.refl (𝟙 (H.obj A)))).hom
      (Iso.refl (𝟙 (H.obj A))).hom := by
  refine squareComm_pasteNat_map_id H.toPseudofunctor (core_left_id (S.tensorIdIso _ _))
    ((SymBicatId.monoidalId U).compγSquare H A) ?_ ?_
  · exact H.compTensorEnd_idComp _ _ _ _ (Iso.ext (Category.id_comp _)) (H.idEndIso_idComp _)
  · change ((λ_ (H.map (𝟙 A))).hom ≫ (H.mapId A).hom) ≫ 𝟙 _ =
      𝟙 _ ◁ (H.map₂ (𝟙 (𝟙 A)) ≫ (H.mapId A).hom) ≫ (ρ_ _).hom
    simp

/-- The right unit squares of a homomorphism preceded by the identity. -/
theorem δEndSquare_idComp (A : M) :
    SquareComm (H.idComp.δEndSquare A) (H.δEndSquare A)
      (H.idCompEnd (Iso.refl (𝟙 (H.obj A))) (H.removeMapId H.ι.hom)).hom
      (Iso.refl (𝟙 (H.obj A))).hom := by
  refine squareComm_pasteNat_map_id H.toPseudofunctor (core_right_id (S.tensorIdIso _ _))
    ((SymBicatId.monoidalId U).compδEndSquare H A) ?_ ?_
  · exact H.compTensorEnd_idComp _ _ _ _ (H.idEndIso_idComp _)
      (Iso.ext (Category.id_comp _))
  · change ((λ_ (H.map (𝟙 A))).hom ≫ (H.mapId A).hom) ≫ 𝟙 _ =
      𝟙 _ ◁ (H.map₂ (𝟙 (𝟙 A)) ≫ (H.mapId A).hom) ≫ (ρ_ _).hom
    simp

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
