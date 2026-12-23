/-
The squares of the braiding of half-braided objects at identities, 2-morphisms and composites.
-/
import Canon.Lemmas.Bicategory.IdentityTransformation
import Canon.Lemmas.FurtherTheory.FusionTwo.ProductSplit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CrossPasting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorBraid

/-!
# The laws of the squares of a braiding

The braiding of a half-braided object with an object `x` is its half-braiding at `x`.  Its square
`crossSquare` at a 1-morphism `f` of the centre and a 1-morphism `g` is pasted from the square of
the half-braiding at `g` and the cell of `f`.  We show that these squares are pseudonatural in both
variables.

## Main results

* `FurtherProofs.EmergentFermions.crossSquare_id`,
  `FurtherProofs.EmergentFermions.crossSquare_idCell`: squares at identities.
* `FurtherProofs.EmergentFermions.crossSquare_naturality`,
  `FurtherProofs.EmergentFermions.crossSquare_comp`: 2-morphisms and composites.
* `FurtherProofs.EmergentFermions.crossSquare_mapId`,
  `FurtherProofs.EmergentFermions.crossSquare_mapComp`: the laws of a transformation.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion FarTopology.Fusion

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C} {a a' a'' : C}
  {h : TwoHalfBraiding MC a} {h' : TwoHalfBraiding MC a'} {h'' : TwoHalfBraiding MC a''}

/-- At an identity of the object that is passed, the square of a braiding is the cell. -/
theorem crossSquare_id {f : a ⟶ a'} (γ : CellOver MC.toTensorAssociator h.app h'.app f) (x : C) :
    crossSquare h.squares γ (𝟙 x) = γ x := by
  have h₂ := ((legsComm_idCell h.app x).sqVPaste (LegsComm.refl (γ x))).comp
    (legsComm_idNat_symm_sqVPaste (γ x))
  rw [← squares_id, whiskerLeft_id, whiskerLeft_id, Category.comp_id, Category.comp_id,
    ← SymBicatGeneral.tensorator_leftUnitor MC.toTensorAssociator f (𝟙 x) (λ_ f) (ρ_ (𝟙 x)) rfl
      unitors_equal.symm,
    ← SymBicatGeneral.tensorator_leftUnitor MC.toTensorAssociator (𝟙 x) f (ρ_ (𝟙 x)) (λ_ f)
      unitors_equal.symm rfl] at h₂
  exact LegsComm.unique (tensorator MC.tensor (𝟙 a) f (𝟙 x) (𝟙 x) ≪≫ MC.tensorHomIso (λ_ f) (ρ_ _))
    (tensorator MC.tensor (𝟙 x) (𝟙 x) (𝟙 a) f ≪≫ MC.tensorHomIso (ρ_ _) (λ_ f))
    (legsComm_crossSquare h.squares γ (𝟙 x)) h₂

/-- At an identity of the braided object, the square of a braiding is that of its half-braiding. -/
theorem crossSquare_idCell {x x' : C} (g : x ⟶ x') :
    crossSquare h.squares (idCell h.app) g = h.squares g := by
  have h₂ := ((LegsComm.refl (h.squares g)).sqVPaste (legsComm_idCell h.app x')).comp
    (legsComm_sqVPaste_idNat_symm (h.squares g))
  rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.id_comp,
    ← SymBicatGeneral.tensorator_rightUnitor MC.toTensorAssociator (𝟙 a) g (λ_ (𝟙 a)) (ρ_ g)
      unitors_equal rfl,
    ← SymBicatGeneral.tensorator_rightUnitor MC.toTensorAssociator g (𝟙 a) (ρ_ g) (λ_ (𝟙 a)) rfl
      unitors_equal] at h₂
  exact LegsComm.unique (tensorator MC.tensor (𝟙 a) (𝟙 a) g (𝟙 x') ≪≫ MC.tensorHomIso (λ_ _) (ρ_ g))
    (tensorator MC.tensor g (𝟙 x') (𝟙 a) (𝟙 a) ≪≫ MC.tensorHomIso (ρ_ g) (λ_ _))
    (legsComm_crossSquare h.squares (idCell h.app) g) h₂

/-- The squares of a braiding respect 2-morphisms. -/
theorem crossSquare_naturality {f f' : a ⟶ a'} {γ : CellOver MC.toTensorAssociator h.app h'.app f}
    {γ' : CellOver MC.toTensorAssociator h.app h'.app f'} {η : f ⟶ f'}
    (hη : CellCompatible γ γ' η) {x x' : C} {g g' : x ⟶ x'} (θ : g ⟶ g') :
    LegsComm (crossSquare h.squares γ g) (crossSquare h.squares γ' g')
      (MC.tensor.map₂ (η ×ₘ θ)) (MC.tensor.map₂ (θ ×ₘ η)) := by
  have h₁ := (LegsComm.inv
    (tensorator MC.tensor (𝟙 a) f g (𝟙 x') ≪≫ MC.tensorHomIso (λ_ f) (ρ_ g))
    (tensorator MC.tensor g (𝟙 x') (𝟙 a) f ≪≫ MC.tensorHomIso (ρ_ g) (λ_ f))
    (legsComm_crossSquare h.squares γ g)).comp <|
    ((legsComm_squares h θ).sqVPaste (hη x')).comp (legsComm_crossSquare h.squares γ' g')
  refine (congrArg₂ (LegsComm _ _) ?_ ?_).mpr h₁
  · rw [Iso.eq_inv_comp]
    exact (map₂_whisker_mapComp_inv MC.tensor (f := 𝟙 a ×ₘ g) (f' := 𝟙 a ×ₘ g') (g := f ×ₘ 𝟙 x')
      (g' := f' ×ₘ 𝟙 x') (η := 𝟙 (𝟙 a) ×ₘ θ) (θ := η ×ₘ 𝟙 (𝟙 x')) (κ := η ×ₘ θ)
      (Prod.ext (by simp) (by simp))).symm
  · rw [Iso.eq_inv_comp]
    exact (map₂_whisker_mapComp_inv MC.tensor (f := g ×ₘ 𝟙 a) (f' := g' ×ₘ 𝟙 a) (g := 𝟙 x' ×ₘ f)
      (g' := 𝟙 x' ×ₘ f') (η := θ ×ₘ 𝟙 (𝟙 a)) (θ := 𝟙 (𝟙 x') ×ₘ η) (κ := θ ×ₘ η)
      (Prod.ext (by simp) (by simp))).symm

/-- The cells of a 1-morphism of the centre pass the naturality squares of the half-braidings. -/
theorem legsComm_cell_exchange {f : a ⟶ a'} {γ : CellOver MC.toTensorAssociator h.app h'.app f}
    (hγ : CellNatural h.squares h'.squares γ) {x x' : C} (g : x ⟶ x') :
    LegsComm (sqVPaste (γ x) (h'.squares g)) (sqVPaste (h.squares g) (γ x'))
      (MC.tensorInterchange f g).hom (MC.tensorInterchange g f).inv := by
  refine LegsComm.inv (MC.tensorInterchange f g).symm (MC.tensorInterchange g f) ?_
  have e := congrArg (· ≫ (α_ _ _ _).hom) (hγ g)
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id] at e
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [e]
  simp

section Composites

variable {f : a ⟶ a'} {f' : a' ⟶ a''} {γ : CellOver MC.toTensorAssociator h.app h'.app f}
  (hγ : CellNatural h.squares h'.squares γ)
  (γ' : CellOver MC.toTensorAssociator h'.app h''.app f') {x x' x'' : C} (g : x ⟶ x')
  (g' : x' ⟶ x'')

include hγ

/-- The squares of a braiding, pasted along a common end, are the square at the composites. -/
theorem legsComm_crossSquare_comp :
    LegsComm (sqVPaste (crossSquare h.squares γ g) (crossSquare h'.squares γ' g'))
      (crossSquare h.squares (compCell γ γ') (g ≫ g')) (tensorator MC.tensor f f' g g').hom
      (tensorator MC.tensor g g' f f').hom := by
  let s : ∀ {y y' z z' : C} (k : y ⟶ y') (l : z ⟶ z'),
      MC.tensorHom (𝟙 y) l ≫ MC.tensorHom k (𝟙 z') ≅ MC.tensorHom k l := fun k l =>
    tensorator MC.tensor (𝟙 _) k l (𝟙 _) ≪≫ MC.tensorHomIso (λ_ k) (ρ_ l)
  have h₁ := FurtherTheory.legsComm_interleave (legsComm_cell_exchange hγ g')
    (legsComm_squares_comp h g g') (legsComm_sqVPaste_compCell γ γ' x'')
  rw [rightComp_inv_eq, leftComp_inv_eq] at h₁
  have h₂ := (LegsComm.inv (whiskerRightIso (s f g) _ ≪≫ whiskerLeftIso _ (s f' g'))
    (whiskerRightIso (FurtherTheory.prodSplit MC.tensor g f) _ ≪≫
      whiskerLeftIso _ (FurtherTheory.prodSplit MC.tensor g' f'))
    ((legsComm_crossSquare h.squares γ g).sqVPaste
      (legsComm_crossSquare h'.squares γ' g'))).comp
    (h₁.comp (legsComm_crossSquare h.squares (compCell γ γ') (g ≫ g')))
  refine (congrArg₂ (LegsComm _ _) ?_ ?_).mpr h₂
  · have e := FurtherTheory.core_map_interleave MC.tensor (p := f ×ₘ g) (q := f' ×ₘ g')
      (p₁ := 𝟙 a ×ₘ g) (p₂ := f ×ₘ 𝟙 x') (q₁ := 𝟙 a' ×ₘ g') (q₂ := f' ×ₘ 𝟙 x'')
      (q₁' := 𝟙 a ×ₘ g') (p₂' := f ×ₘ 𝟙 x'') (m := 𝟙 a ×ₘ (g ≫ g')) (n := (f ≫ f') ×ₘ 𝟙 x'')
      (Iso.prod (λ_ f) (ρ_ g)) (Iso.prod (λ_ f') (ρ_ g'))
      (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ g' ≪≫ (ρ_ g').symm)).hom
      (Iso.prod (λ_ (𝟙 a)) (Iso.refl (g ≫ g'))).hom (Iso.prod (Iso.refl (f ≫ f')) (λ_ (𝟙 x''))).hom
      (Iso.prod (λ_ (f ≫ f')) (ρ_ (g ≫ g'))).hom (𝟙 _) (by
        refine Prod.ext ?_ ?_
        · change FurtherTheory.interleave (ρ_ f ≪≫ (λ_ f).symm).hom (λ_ (𝟙 a)).hom (𝟙 (f ≫ f')) ≫
            (λ_ (f ≫ f')).hom = (λ_ f).hom ▷ (𝟙 a' ≫ f') ≫ f ◁ (λ_ f').hom ≫ 𝟙 (f ≫ f')
          simp only [FurtherTheory.interleave, Iso.trans_hom, Iso.symm_hom]
          bicategory
        · change FurtherTheory.interleave (λ_ g' ≪≫ (ρ_ g').symm).hom (𝟙 (g ≫ g'))
            (λ_ (𝟙 x'')).hom ≫ (ρ_ (g ≫ g')).hom =
              (ρ_ g).hom ▷ (g' ≫ 𝟙 x'') ≫ g ◁ (ρ_ g').hom ≫ 𝟙 (g ≫ g')
          simp only [FurtherTheory.interleave, Iso.trans_hom, Iso.symm_hom]
          bicategory)
    rw [PrelaxFunctor.map₂_id, Category.comp_id] at e
    rw [Iso.eq_inv_comp]
    exact (Category.assoc _ _ _).trans e.symm
  · have e := FurtherTheory.prodSplit_comp MC.tensor g f g' f'
    rw [show (FurtherTheory.prodSwap MC.tensor g' f).hom = (MC.tensorInterchange g' f).inv from
      (Category.assoc _ _ _).symm] at e
    rw [Iso.eq_inv_comp]
    exact (Category.assoc _ _ _).trans e.symm

/-- The squares of a braiding at composites. -/
theorem crossSquare_comp :
    crossSquare h.squares (compCell γ γ') (g ≫ g') =
      whiskerRightIso (tensorator MC.tensor f f' g g').symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (crossSquare h'.squares γ' g') ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (crossSquare h.squares γ g) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (tensorator MC.tensor g g' f f') := by
  refine LegsComm.unique (tensorator MC.tensor f f' g g') (tensorator MC.tensor g g' f f')
    (legsComm_crossSquare_comp hγ γ' g g') ?_
  simp [LegsComm, sqVPaste]

end Composites

/-- The unit law of the squares of a braiding. -/
theorem crossSquare_mapId (h : TwoHalfBraiding MC a) (x : C) :
    (crossSquare h.squares (idCell h.app) (𝟙 x)).hom ≫ h.app x ◁ (MC.tensorIdIso x a).hom =
      (MC.tensorIdIso a x).hom ▷ h.app x ≫ (λ_ (h.app x)).hom ≫ (ρ_ (h.app x)).inv := by
  rw [crossSquare_id]
  exact (legsComm_idCell h.app x).symm

/-- The composition law of the squares of a braiding. -/
theorem crossSquare_mapComp (f : TwoHalfBraiding.Hom h h') (f' : TwoHalfBraiding.Hom h' h'')
    {x x' x'' : C} (g : x ⟶ x') (g' : x' ⟶ x'') :
    (crossSquare h.squares (compCell f.cell f'.cell) (g ≫ g')).hom ≫
        h.app x ◁ (tensorator MC.tensor g g' f.hom f'.hom).inv =
      (tensorator MC.tensor f.hom f'.hom g g').inv ▷ h''.app x'' ≫ (α_ _ _ _).hom ≫
        _ ◁ (crossSquare h'.squares f'.cell g').hom ≫ (α_ _ _ _).inv ≫
        (crossSquare h.squares f.cell g).hom ▷ _ ≫ (α_ _ _ _).hom := by
  rw [crossSquare_comp f.natural]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.comp_id]

end FurtherProofs.EmergentFermions

end
