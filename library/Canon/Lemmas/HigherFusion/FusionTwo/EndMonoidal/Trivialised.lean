import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.UnitSquare

/-!
# 2-morphisms between trivialised 1-morphisms

A 2-morphism between 1-morphisms isomorphic to an identity respects these isomorphisms when it
carries one to the other.  Such 2-morphisms are closed under composition, whiskering and
pseudofunctors, contain the coherence isomorphisms, and are determined by source and target.

## Main results

* `HigherFusion.IsTriv.eq`: two such 2-morphisms with the same source and target are equal.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {P : Type u₂} [Bicategory.{w₂, v₂} P]

/-- The trivialisation of a composite of trivialised 1-morphisms. -/
abbrev trivComp {o : Q} {f g : o ⟶ o} (e : f ≅ 𝟙 o) (e' : g ≅ 𝟙 o) : f ≫ g ≅ 𝟙 o :=
  whiskerRightIso e g ≪≫ λ_ g ≪≫ e'

/-- The trivialisation of the image of a trivialised 1-morphism. -/
abbrev trivMap (K : P ⥤ᵖ Q) {o : P} {f : o ⟶ o} (e : f ≅ 𝟙 o) : K.map f ≅ 𝟙 (K.obj o) :=
  K.map₂Iso e ≪≫ K.mapId o

/-- The 2-morphism `η` carries `e'` to `e`. -/
def IsTriv {o : Q} {f g : o ⟶ o} (η : f ⟶ g) (e : f ≅ 𝟙 o) (e' : g ≅ 𝟙 o) : Prop :=
  η ≫ e'.hom = e.hom

namespace IsTriv

variable {o : Q} {f g h k : o ⟶ o} {ef : f ≅ 𝟙 o} {eg : g ≅ 𝟙 o} {eh : h ≅ 𝟙 o}

/-- Two trivialised 2-morphisms with the same source and target are equal. -/
theorem eq {η θ : f ⟶ g} (hη : IsTriv η ef eg) (hθ : IsTriv θ ef eg) : η = θ := by
  rw [← cancel_mono eg.hom]
  exact hη.trans hθ.symm

/-- Identities are trivialised. -/
theorem id : IsTriv (𝟙 f) ef ef :=
  Category.id_comp _

/-- Trivialised 2-morphisms compose. -/
theorem comp {η : f ⟶ g} {θ : g ⟶ h} (hη : IsTriv η ef eg) (hθ : IsTriv θ eg eh) :
    IsTriv (η ≫ θ) ef eh := by
  unfold IsTriv at *
  rw [Category.assoc, hθ, hη]

/-- The inverse of a trivialised 2-morphism is trivialised. -/
theorem inv {η : f ≅ g} (hη : IsTriv η.hom ef eg) : IsTriv η.inv eg ef := by
  unfold IsTriv at *
  rw [← hη, Iso.inv_hom_id_assoc]

/-- The comparison of two trivialisations is trivialised. -/
theorem of_iso (e : f ≅ 𝟙 o) (e' : g ≅ 𝟙 o) : IsTriv (e ≪≫ e'.symm).hom e e' := by
  simp [IsTriv]

/-- The comparison of two trivialisations, written as a composite, is trivialised. -/
theorem of_iso_hom (e : f ≅ 𝟙 o) (e' : g ≅ 𝟙 o) : IsTriv (e.hom ≫ e'.inv) e e' := by
  simp [IsTriv]

/-- The inverse of a trivialisation is trivialised. -/
theorem of_iso_inv (e : f ≅ 𝟙 o) : IsTriv e.inv (Iso.refl (𝟙 o)) e := by
  simp [IsTriv]

/-- Left whiskering preserves trivialised 2-morphisms. -/
theorem whiskerLeft {η : f ⟶ g} (hη : IsTriv η ef eg) :
    IsTriv (h ◁ η) (trivComp eh ef) (trivComp eh eg) := by
  unfold IsTriv at *
  simp only [Iso.trans_hom, whiskerRightIso_hom]
  rw [← Category.assoc, whisker_exchange, Category.assoc, leftUnitor_naturality_assoc, hη]

/-- Right whiskering preserves trivialised 2-morphisms. -/
theorem whiskerRight {η : f ⟶ g} (hη : IsTriv η ef eg) :
    IsTriv (η ▷ h) (trivComp ef eh) (trivComp eg eh) := by
  unfold IsTriv at *
  simp only [Iso.trans_hom, whiskerRightIso_hom]
  rw [← comp_whiskerRight_assoc, hη]

/-- The associator is trivialised. -/
theorem associator_hom :
    IsTriv (α_ f g h).hom (trivComp (trivComp ef eg) eh) (trivComp ef (trivComp eg eh)) := by
  unfold IsTriv
  simp only [Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  bicategory

/-- The inverse associator is trivialised. -/
theorem associator_inv :
    IsTriv (α_ f g h).inv (trivComp ef (trivComp eg eh)) (trivComp (trivComp ef eg) eh) :=
  associator_hom.inv

/-- The left unitor is trivialised. -/
theorem leftUnitor_hom : IsTriv (λ_ f).hom (trivComp (Iso.refl (𝟙 o)) ef) ef := by
  simp [IsTriv]

/-- The inverse left unitor is trivialised. -/
theorem leftUnitor_inv : IsTriv (λ_ f).inv ef (trivComp (Iso.refl (𝟙 o)) ef) :=
  leftUnitor_hom.inv

/-- The right unitor is trivialised. -/
theorem rightUnitor_hom : IsTriv (ρ_ f).hom (trivComp ef (Iso.refl (𝟙 o))) ef := by
  simp only [IsTriv, Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom, Category.comp_id]
  rw [← cancel_epi (ρ_ f).inv]
  simp

/-- The inverse right unitor is trivialised. -/
theorem rightUnitor_inv : IsTriv (ρ_ f).inv ef (trivComp ef (Iso.refl (𝟙 o))) :=
  rightUnitor_hom.inv

section Map

variable (K : P ⥤ᵖ Q) {p : P} {x y : p ⟶ p} {ex : x ≅ 𝟙 p} {ey : y ≅ 𝟙 p}

/-- Pseudofunctors preserve trivialised 2-morphisms. -/
theorem map₂ {η : x ⟶ y} (hη : IsTriv η ex ey) :
    IsTriv (K.map₂ η) (trivMap K ex) (trivMap K ey) := by
  unfold IsTriv at *
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom]
  rw [← K.map₂_comp_assoc, hη]

/-- The composition constraint is trivialised. -/
theorem mapComp_hom :
    IsTriv (K.mapComp x y).hom (trivMap K (trivComp ex ey))
      (trivComp (trivMap K ex) (trivMap K ey)) := by
  simp only [IsTriv, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂_comp, K.map₂_whisker_right, K.map₂_left_unitor, Category.assoc,
    Iso.inv_hom_id_assoc, comp_whiskerRight]

/-- The unit constraint is trivialised. -/
theorem mapId_hom : IsTriv (K.mapId p).hom (trivMap K (Iso.refl (𝟙 p))) (Iso.refl _) := by
  simp only [IsTriv, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.refl_hom, K.map₂_id,
    Category.id_comp, Category.comp_id]

end Map

/-- A square that passes the trivialisations of two opposite sides through the other two is
trivialised. -/
theorem square {x y u : o ⟶ o} {ex : x ≅ 𝟙 o} {eu : u ≅ 𝟙 o} {ey : y ≅ 𝟙 o}
    {N : x ≫ u ⟶ u ≫ y} (hN : N ≫ u ◁ ey.hom ≫ (ρ_ u).hom = ex.hom ▷ u ≫ (λ_ u).hom) :
    IsTriv N (trivComp ex eu) (trivComp eu ey) := by
  unfold IsTriv
  simp only [Iso.trans_hom, whiskerRightIso_hom]
  have h : eu.hom ▷ y ≫ (λ_ y).hom ≫ ey.hom = u ◁ ey.hom ≫ (ρ_ u).hom ≫ eu.hom := by
    rw [← leftUnitor_naturality, ← Category.assoc, ← whisker_exchange, Category.assoc,
      unitors_equal, rightUnitor_naturality]
  rw [h, reassoc_of% hN]

end IsTriv

/-- The trivialisations through a composite of pseudofunctors agree. -/
theorem trivMap_comp {R : Type u₃} [Bicategory.{w₃, v₃} R] (F : R ⥤ᵖ P) (G : P ⥤ᵖ Q) {p : R}
    {f : p ⟶ p} (e : f ≅ 𝟙 p) : trivMap (F.comp G) e = trivMap G (trivMap F e) :=
  Iso.ext (by
    change G.map₂ (F.map₂ e.hom) ≫ G.map₂ (F.mapId p).hom ≫ (G.mapId (F.obj p)).hom =
      G.map₂ (F.map₂ e.hom ≫ (F.mapId p).hom) ≫ (G.mapId (F.obj p)).hom
    rw [G.map₂_comp, Category.assoc])

/-- The naturality of a transformation at a trivialised 1-morphism passes the trivialisation. -/
theorem naturality_trivMap {K K' : P ⥤ᵖ Q} (ξ : K ⟶ K') {p : P} {t : p ⟶ p} (e : t ≅ 𝟙 p) :
    (ξ.naturality t).hom ≫ ξ.app p ◁ (trivMap K' e).hom ≫ (ρ_ (ξ.app p)).hom =
      (trivMap K e).hom ▷ ξ.app p ≫ (λ_ (ξ.app p)).hom :=
  naturality_of_iso_id ξ e

end HigherFusion
