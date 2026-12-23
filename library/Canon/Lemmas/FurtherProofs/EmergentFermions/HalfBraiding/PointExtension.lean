import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.ModificationExtension

/-!
# Extensions at the generator

Let every object be a retract of `R`. The extension of a transformation on the endomorphisms of `R`
agrees with it at `R`, and the natural family that extends a 2-isomorphism at `R` has it as a
member.

## Main results

* `FurtherProofs.EmergentFermions.componentSelfIso_naturality`: the extension of a transformation.
* `FurtherProofs.EmergentFermions.exists_isoFamily_extending`: the extension of a 2-isomorphism.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {R : M} {F F' : M ⥤ᵖ D}

section Transformation

variable (t : PointTrans R F F') (r : ∀ X, PointRetraction R X)
  (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b))

/-- The component of the extension at the generator. -/
def componentSelfIso : t.component r hD R ≅ t.app :=
  (λ_ _).symm ≪≫ whiskerRightIso (F.mapId R).symm _ ≪≫ t.square r hD (𝟙 R) ≪≫
    whiskerLeftIso _ (F'.mapId R) ≪≫ ρ_ _

/-- The square of the extension at an endomorphism of the generator. -/
theorem square_eq_extendNaturality (c : R ⟶ R) : (t.square r hD c).hom =
    (t.extendNaturality r hD c).hom ≫ (componentSelfIso t r hD).hom ▷ F'.map c := by
  have h : F.map₂ (λ_ c).inv = (λ_ (F.map c)).inv ≫ (F.mapId R).inv ▷ F.map c ≫
      (F.mapComp (𝟙 R) c).inv := by
    rw [← cancel_epi (F.map₂ (λ_ c).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id,
      Pseudofunctor.map₂_left_unitor]
    simp
  rw [t.square_congr r hD (λ_ c), t.square_comp' r hD (𝟙 R) c, h]
  simp only [componentSelfIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc,
    Pseudofunctor.map₂_left_unitor, Bicategory.whiskerLeft_comp, whiskerLeft_inv_hom_assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  bicategory

/-- The square of a transformation on the endomorphisms of the generator. -/
theorem square_eq_naturality (c : R ⟶ R) : (t.square r hD c).hom =
    F.map c ◁ (componentSelfIso t r hD).hom ≫ (t.naturality c).hom := by
  have h₁ : F.map₂ (ρ_ c).inv = (ρ_ (F.map c)).inv ≫ F.map c ◁ (F.mapId R).inv ≫
      (F.mapComp c (𝟙 R)).inv := by
    rw [← cancel_epi (F.map₂ (ρ_ c).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id,
      Pseudofunctor.map₂_right_unitor]
    simp
  have h := (t.componentIso r hD R).hom.comm c (𝟙 R)
  simp at h
  rw [t.square_congr r hD (ρ_ c), h₁]
  simp only [componentSelfIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
    Pseudofunctor.map₂_right_unitor]
  simp
  rw [← reassoc_of% h, whiskerLeft_inv_hom_assoc, associator_inv_naturality_right_assoc,
    Iso.hom_inv_id_assoc, ← whisker_exchange_assoc]
  simp

/-- The extension agrees with the transformation on the endomorphisms of the generator. -/
theorem componentSelfIso_naturality (c : R ⟶ R) :
    F.map c ◁ (componentSelfIso t r hD).hom ≫ (t.naturality c).hom =
      (t.extendNaturality r hD c).hom ≫ (componentSelfIso t r hD).hom ▷ F'.map c :=
  (square_eq_naturality t r hD c).symm.trans (square_eq_extendNaturality t r hD c)

end Transformation

variable {θ θ' : F ⟶ F'}

/-- A 2-isomorphism at a generator that commutes with its endomorphisms is a member of a natural
family. -/
theorem exists_isoFamily_extending (r : ∀ X, PointRetraction R X) (Γ : θ.app R ≅ θ'.app R)
    (hΓ : ∀ c : R ⟶ R,
      F.map c ◁ Γ.hom ≫ (θ'.naturality c).hom = (θ.naturality c).hom ≫ Γ.hom ▷ F'.map c) :
    ∃ e : ∀ X, θ.app X ≅ θ'.app X, e R = Γ ∧ ∀ {X Y : M} (f : X ⟶ Y),
      F.map f ◁ (e Y).hom ≫ (θ'.naturality f).hom =
        (θ.naturality f).hom ≫ (e X).hom ▷ F'.map f := by
  have hΓ' (c : R ⟶ R) :
      F.map c ◁ Γ.inv ≫ (θ.naturality c).hom = (θ'.naturality c).hom ≫ Γ.inv ▷ F'.map c := by
    rw [← cancel_mono (Γ.hom ▷ F'.map c)]
    simp only [Category.assoc, ← hΓ, inv_hom_whiskerRight, Category.comp_id,
      whiskerLeft_inv_hom_assoc]
  let m := Pseudofunctor.StrongTrans.modificationOfPoint r Γ.hom hΓ
  let m' := Pseudofunctor.StrongTrans.modificationOfPoint r Γ.inv hΓ'
  have h {X : M} (x : R ⟶ X) :
      F.map x ◁ m.app X = (θ.naturality x).hom ≫ Γ.hom ▷ F'.map x ≫ (θ'.naturality x).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact Pseudofunctor.StrongTrans.whiskerLeft_modificationOfPoint_app r Γ.hom hΓ x
  have h' {X : M} (x : R ⟶ X) :
      F.map x ◁ m'.app X = (θ'.naturality x).hom ≫ Γ.inv ▷ F'.map x ≫ (θ.naturality x).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact Pseudofunctor.StrongTrans.whiskerLeft_modificationOfPoint_app r Γ.inv hΓ' x
  refine ⟨fun X => ⟨m.app X, m'.app X, PointTrans.hom_ext_point (r X) (by simp [h, h']),
    PointTrans.hom_ext_point (r X) (by simp [h, h'])⟩, Iso.ext ?_, fun f => m.naturality f⟩
  refine eq_of_whiskerRight (ρ_ _ ≪≫ F'.mapId R) ((cancel_epi (θ.naturality (𝟙 R)).hom).1 ?_)
  exact (m.naturality (𝟙 R)).symm.trans (by simp [h])

end FurtherProofs.EmergentFermions

end
