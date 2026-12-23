import Canon.Lemmas.Bicategory.IdentityTransformation
import Canon.Lemmas.Bicategory.TransformationCubes
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.SplitTensorMod

/-!
# Ends of monoidal homomorphisms followed by the identity

The associativity and unit squares of a monoidal homomorphism `H` followed by the identity are those
of `H`, up to unitors at their ends.

* `CategoryTheory.Bicategory.MonoidalHomomorphismData.ωSquare_compId`, `γSquare_compId` and
  `δEndSquare_compId`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Core

variable {C : Type*} [Bicategory C]

/-- The comparison of an end followed by an identity, over plain cells. -/
theorem core_end_id {P Q R : C} {t : P ⟶ P} (e : t ≅ 𝟙 P) {f z : P ⟶ Q} {g : Q ⟶ R}
    (T : t ≫ f ≅ z) (L : z ≅ f) (h : T.hom ≫ L.hom = e.hom ▷ f ≫ (λ_ f).hom) :
    (whiskerLeftIso (t ≫ 𝟙 P) (Iso.refl (f ≫ g)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso t (ρ_ f ≪≫ (λ_ f).symm).symm ≪≫
          (α_ _ _ _).symm) g ≪≫ α_ _ _ _ ≪≫ whiskerRightIso T (𝟙 Q ≫ g)).hom ≫
        (whiskerRightIso L (𝟙 Q ≫ g) ≪≫ whiskerLeftIso f (λ_ g)).hom =
      (ρ_ t ≪≫ e).hom ▷ (f ≫ g) ≫ (λ_ (f ≫ g)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    Iso.symm_inv, Iso.trans_inv]
  calc _ = 𝟙 _ ⊗≫ (T.hom ≫ L.hom) ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [h]; bicategory

/-- A square pasted with the identity is the square. -/
theorem squareComm_pasteNat_id {a b a' b' : C} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ a}
    {x' : a' ⟶ a'} {y z : a ⟶ b} {y' z' : a' ⟶ b'} {κ : u ≫ x' ≅ x ≫ u} {σ : u ≫ y' ≅ y ≫ v}
    {τ : u ≫ z' ≅ z ≫ v} {c : x ≅ 𝟙 a} {c' : x' ≅ 𝟙 a'} {m : x ≫ y ≅ z} {m' : x' ≫ y' ≅ z'}
    {n : z ≅ y} {n' : z' ≅ y'} (hκ : SquareComm κ (idNat u) c.hom c'.hom)
    (h : SquareComm (pasteNat κ ((Pseudofunctor.id C).mapSquare σ)) τ m.hom m'.hom)
    (hm : m.hom ≫ n.hom = c.hom ▷ y ≫ (λ_ y).hom)
    (hm' : m'.hom ≫ n'.hom = c'.hom ▷ y' ≫ (λ_ y').hom) : SquareComm τ σ n.hom n'.hom := by
  have e : (Pseudofunctor.id C).mapSquare σ = σ := by
    ext
    change 𝟙 _ ≫ σ.hom ≫ 𝟙 _ = _
    simp
  rw [e] at h
  have h₂ := (hκ.whiskerRight σ).comp (SquareComm.leftUnitor_hom σ)
  rw [← hm, ← hm'] at h₂
  exact SquareComm.of_comp_left h h₂

/-- An associativity square of the identity, over plain cells. -/
theorem core_assoc_id {P Q : C} {a : P ⟶ Q} {t : P ⟶ P} {t' : Q ⟶ Q} (e : t ≅ 𝟙 P)
    (e' : t' ≅ 𝟙 Q) :
    SquareComm ((whiskerRightIso e (𝟙 P ≫ a) ≪≫ λ_ _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm ≪≫
        whiskerLeftIso a (e'.symm ≪≫ (ρ_ _).symm)).symm ≪≫ (α_ _ _ _).symm) (idNat a)
      (ρ_ t ≪≫ e).hom (ρ_ t' ≪≫ e').hom := by
  refine SquareComm.of_inv_eq _ _ ?_
  simp only [idNat, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ (e.inv ≫ e.hom) ▷ a ⊗≫ a ◁ (e'.inv ≫ e'.hom) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

/-- A left unit square of the identity, over plain cells. -/
theorem core_left_id {P Q : C} {l : P ⟶ Q} {t : P ⟶ P} (e : t ≅ 𝟙 P) :
    SquareComm (ρ_ l ≪≫ ((λ_ _).symm ≪≫ (λ_ _).symm ≪≫ whiskerRightIso e.symm (𝟙 P ≫ l)) ≪≫
        (α_ _ _ _).symm) (idNat l) (ρ_ t ≪≫ e).hom (Iso.refl (𝟙 Q)).hom := by
  unfold SquareComm
  simp only [idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.refl_hom]
  calc _ = 𝟙 _ ⊗≫ (e.inv ≫ e.hom) ▷ l ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

/-- A right unit square of the identity, over plain cells. -/
theorem core_right_id {P Q : C} {l : P ⟶ Q} {t : P ⟶ P} (e : t ≅ 𝟙 P) :
    SquareComm (ρ_ l ≪≫ (whiskerRightIso e (𝟙 P ≫ l) ≪≫ λ_ _ ≪≫ λ_ _).symm ≪≫
        (α_ _ _ _).symm) (idNat l) (ρ_ t ≪≫ e).hom (Iso.refl (𝟙 Q)).hom := by
  unfold SquareComm
  simp only [idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, Iso.refl_hom]
  calc _ = 𝟙 _ ⊗≫ (e.inv ≫ e.hom) ▷ l ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

end Core

namespace MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  (H : MonoidalHomomorphismData U U')

/-- A homomorphism followed by the identity. -/
abbrev compId : MonoidalHomomorphismData U U' :=
  SymBicatComp.compMonoidal H (SymBicatId.monoidalId U')

section Ends

variable {A B : M} {P Q : M'} {Z₁ Y₁ : P ⟶ H.obj A} {Z₂ Y₂ : Q ⟶ H.obj B}

/-- The comparison of the ends of the two homomorphisms. -/
abbrev compIdEnd (f₁ : Z₁ ≅ Y₁) (f₂ : Z₂ ≅ Y₂) : H.compId.tensorEnd Z₁ Z₂ ≅ H.tensorEnd Y₁ Y₂ :=
  whiskerRightIso (S'.tensorHomIso f₁ f₂) _ ≪≫ whiskerLeftIso _ (λ_ (H.χApp A B))

/-- The comparison of an end of a composite with the identity. -/
theorem compTensorEnd_id (e₁ : 𝟙 P ≫ Y₁ ≅ Z₁) (e₂ : 𝟙 Q ≫ Y₂ ≅ Z₂) (f₁ : Z₁ ≅ Y₁) (f₂ : Z₂ ≅ Y₂)
    (h₁ : e₁ ≪≫ f₁ = λ_ Y₁) (h₂ : e₂ ≪≫ f₂ = λ_ Y₂) :
    (compTensorEnd (H := H) (K := SymBicatId.monoidalId U') (X₁ := 𝟙 P) (X₂ := 𝟙 Q) e₁ e₂).hom ≫
        (H.compIdEnd f₁ f₂).hom =
      (ρ_ _ ≪≫ S'.tensorIdIso P Q).hom ▷ H.tensorEnd Y₁ Y₂ ≫ (λ_ _).hom := by
  refine core_end_id (S'.tensorIdIso P Q) (tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso e₁ e₂)
    (S'.tensorHomIso f₁ f₂) ?_
  have h := SymBicatGeneral.tensorator_leftUnitor S' Y₁ Y₂ (e₁ ≪≫ f₁) (e₂ ≪≫ f₂)
    (congrArg Iso.hom h₁) (congrArg Iso.hom h₂)
  rw [← h, Iso.trans_hom, Category.assoc]
  congr 1
  exact (S'.tensor.map₂_comp _ _).symm

end Ends

/-- The associativity squares of a homomorphism followed by the identity. -/
theorem ωSquare_compId (A B C : M) :
    SquareComm (H.compId.ωSquare A B C) (H.ωSquare A B C)
      (H.compIdEnd (λ_ (H.χApp A B)) (Iso.refl (𝟙 (H.obj C)))).hom
      (H.compIdEnd (Iso.refl (𝟙 (H.obj A))) (λ_ (H.χApp B C))).hom := by
  refine squareComm_pasteNat_id (core_assoc_id (S'.tensorIdIso _ _) (S'.tensorIdIso _ _))
    (H.compωSquare (SymBicatId.monoidalId U') A B C) ?_ ?_
  · rw [compEndLeft_eq]
    exact H.compTensorEnd_id _ _ _ _ (Iso.ext (Category.id_comp _))
      (Iso.ext ((Category.comp_id _).trans (Category.comp_id _)))
  · rw [compEndRight_eq]
    exact H.compTensorEnd_id _ _ _ _ (Iso.ext ((Category.comp_id _).trans (Category.comp_id _)))
      (Iso.ext (Category.id_comp _))

/-- The left unit squares of a homomorphism followed by the identity. -/
theorem γSquare_compId (A : M) :
    SquareComm (H.compId.γSquare A) (H.γSquare A)
      (H.compIdEnd (λ_ H.ι.hom) (Iso.refl (𝟙 (H.obj A)))).hom (Iso.refl (𝟙 (H.obj A))).hom := by
  refine squareComm_pasteNat_id (core_left_id (S'.tensorIdIso _ _))
    (H.compγSquare (SymBicatId.monoidalId U') A) ?_ ?_
  · exact H.compTensorEnd_id _ _ _ _ (Iso.ext (Category.id_comp _))
      (Iso.ext ((Category.comp_id _).trans (Category.comp_id _)))
  · change ((λ_ (𝟙 (H.obj A))).hom ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ▷ 𝟙 _ ≫ (λ_ _).hom
    simp

/-- The right unit squares of a homomorphism followed by the identity. -/
theorem δEndSquare_compId (A : M) :
    SquareComm (H.compId.δEndSquare A) (H.δEndSquare A)
      (H.compIdEnd (Iso.refl (𝟙 (H.obj A))) (λ_ H.ι.hom)).hom (Iso.refl (𝟙 (H.obj A))).hom := by
  refine squareComm_pasteNat_id (core_right_id (S'.tensorIdIso _ _))
    (H.compδEndSquare (SymBicatId.monoidalId U') A) ?_ ?_
  · exact H.compTensorEnd_id _ _ _ _
      (Iso.ext ((Category.comp_id _).trans (Category.comp_id _))) (Iso.ext (Category.id_comp _))
  · change ((λ_ (𝟙 (H.obj A))).hom ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ▷ 𝟙 _ ≫ (λ_ _).hom
    simp

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
