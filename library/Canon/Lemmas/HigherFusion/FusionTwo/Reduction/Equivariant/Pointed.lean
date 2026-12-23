/-
Objects with 1-morphisms into their images under a family of pseudofunctors.
-/
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# Pointed objects of a family of pseudofunctors

For a family `T g` of pseudofunctors of a bicategory `M` to itself, an object `X` with a
1-morphism `X ⟶ T g X` for every `g` is a pointed object.  Its 1-morphisms are 1-morphisms of `M`
with a square for each `g`, its 2-morphisms those of `M` that commute with the squares.  The
underlying object is a pseudofunctor to `M` and the given 1-morphisms are strong transformations
from it to its composites with the `T g`.

* `HigherFusion.Reduction.Pointed`: the bicategory.
* `HigherFusion.Reduction.Pointed.forget`, `HigherFusion.Reduction.Pointed.ptTrans`: the
  pseudofunctor and the transformations.
-/

universe t w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

variable {M : Type u} [Bicategory.{w, v} M]

/-- A change of the second legs of two squares keeps commuting pairs of 2-cells. -/
theorem legsComm_congr_right {a b a' b' : M} {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'}
    {v v' v₂ v₂' : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {s : u ⟶ u₂}
    {t : v ⟶ v₂} (h : LegsComm n m s t) (c : v ≅ v') (d : v₂ ≅ v₂') {t' : v' ⟶ v₂'}
    (ht : c.hom ≫ t' = t ≫ d.hom) :
    LegsComm (n ≪≫ whiskerLeftIso x c) (m ≪≫ whiskerLeftIso x d) s t' := by
  unfold LegsComm at *
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [reassoc_of% h, ← whiskerLeft_comp, ← whiskerLeft_comp, ht]

variable {K : Type t}

/-- An object with a 1-morphism into each of its images under a family of pseudofunctors. -/
structure Pointed (T : K → M ⥤ᵖ M) where
  /-- The object. -/
  obj : M
  /-- The 1-morphisms into the images. -/
  pt (g : K) : obj ⟶ (T g).obj obj

namespace Pointed

variable {T : K → M ⥤ᵖ M}

/-- A 1-morphism with squares over the given 1-morphisms. -/
structure Hom (X Y : Pointed T) where
  /-- The 1-morphism. -/
  hom : X.obj ⟶ Y.obj
  /-- The squares. -/
  sq (g : K) : hom ≫ Y.pt g ≅ X.pt g ≫ (T g).map hom

/-- The square of an identity. -/
def idSq (X : Pointed T) (g : K) : 𝟙 X.obj ≫ X.pt g ≅ X.pt g ≫ (T g).map (𝟙 X.obj) :=
  (λ_ _ ≪≫ (ρ_ _).symm) ≪≫ whiskerLeftIso (X.pt g) ((T g).mapId X.obj).symm

/-- The square of a composite. -/
def compSq {X Y Z : Pointed T} (f : Hom X Y) (f' : Hom Y Z) (g : K) :
    (f.hom ≫ f'.hom) ≫ Z.pt g ≅ X.pt g ≫ (T g).map (f.hom ≫ f'.hom) :=
  sqVPaste (f.sq g) (f'.sq g) ≪≫ whiskerLeftIso (X.pt g) ((T g).mapComp f.hom f'.hom).symm

instance categoryStruct : CategoryStruct (Pointed T) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, idSq X⟩
  comp f f' := ⟨f.hom ≫ f'.hom, compSq f f'⟩

/-- A 2-morphism commuting with the squares. -/
def IsCompat {X Y : Pointed T} (f f' : X ⟶ Y) (γ : f.hom ⟶ f'.hom) : Prop :=
  ∀ g, LegsComm (f.sq g) (f'.sq g) γ ((T g).map₂ γ)

instance homCategory (X Y : Pointed T) : Category.{w} (X ⟶ Y) where
  Hom f f' := {γ : f.hom ⟶ f'.hom // IsCompat f f' γ}
  id f := ⟨𝟙 f.hom, fun g => by
    rw [(T g).map₂_id]
    exact LegsComm.refl _⟩
  comp η θ := ⟨η.1 ≫ θ.1, fun g => by
    rw [(T g).map₂_comp]
    exact (η.2 g).comp (θ.2 g)⟩
  id_comp η := Subtype.ext (Category.id_comp η.1)
  comp_id η := Subtype.ext (Category.comp_id η.1)
  assoc η θ ζ := Subtype.ext (Category.assoc η.1 θ.1 ζ.1)

/-- 2-morphisms are equal when the underlying ones are. -/
@[ext]
theorem hom₂_ext {X Y : Pointed T} {f f' : X ⟶ Y} {η θ : f ⟶ f'} (h : η.1 = θ.1) : η = θ :=
  Subtype.ext h

/-- An isomorphism of 1-morphisms from a compatible invertible 2-morphism. -/
@[simps]
def isoMk {X Y : Pointed T} {f f' : X ⟶ Y} (e : f.hom ≅ f'.hom) (h : IsCompat f f' e.hom) :
    f ≅ f' where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun g => LegsComm.inv e ((T g).map₂Iso e) (h g)⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- Whiskering on the left keeps compatibility. -/
theorem isCompat_whiskerLeft {X Y Z : Pointed T} (f : X ⟶ Y) {g g' : Y ⟶ Z}
    (η : g ⟶ g') : IsCompat (f ≫ g) (f ≫ g') (f.hom ◁ η.1) := fun i => by
  have h := (LegsComm.refl (f.sq i)).sqVPaste (η.2 i)
  simp only [id_whiskerRight, Category.id_comp] at h
  refine legsComm_congr_right h _ _ ?_
  simp [(T i).map₂_whisker_left]

/-- Whiskering on the right keeps compatibility. -/
theorem isCompat_whiskerRight {X Y Z : Pointed T} {f f' : X ⟶ Y} (η : f ⟶ f')
    (g : Y ⟶ Z) : IsCompat (f ≫ g) (f' ≫ g) (η.1 ▷ g.hom) := fun i => by
  have h := LegsComm.sqVPaste (η.2 i) (LegsComm.refl (g.sq i))
  simp only [whiskerLeft_id, Category.comp_id] at h
  refine legsComm_congr_right h _ _ ?_
  simp [(T i).map₂_whisker_right]

/-- Associators are compatible. -/
theorem isCompat_associator {X Y Z W : Pointed T} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    IsCompat ((f ≫ g) ≫ h) (f ≫ g ≫ h) (α_ f.hom g.hom h.hom).hom := fun i => by
  change LegsComm (compSq (⟨f.hom ≫ g.hom, compSq f g⟩ : Hom X Z) h i)
    (compSq f (⟨g.hom ≫ h.hom, compSq g h⟩ : Hom Y W) i) _ _
  simp only [LegsComm, compSq, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, (T i).map₂_associator]
  simp
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

/-- Left unitors are compatible. -/
theorem isCompat_leftUnitor {X Y : Pointed T} (f : X ⟶ Y) :
    IsCompat (𝟙 X ≫ f) f (λ_ f.hom).hom := fun i => by
  change LegsComm (compSq (⟨𝟙 X.obj, idSq X⟩ : Hom X X) f i) (f.sq i) _ _
  simp only [LegsComm, compSq, idSq, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, (T i).map₂_left_unitor]
  simp

/-- Right unitors are compatible. -/
theorem isCompat_rightUnitor {X Y : Pointed T} (f : X ⟶ Y) :
    IsCompat (f ≫ 𝟙 Y) f (ρ_ f.hom).hom := fun i => by
  change LegsComm (compSq f (⟨𝟙 Y.obj, idSq Y⟩ : Hom Y Y) i) (f.sq i) _ _
  simp only [LegsComm, compSq, idSq, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, (T i).map₂_right_unitor]
  simp
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

instance bicategory : Bicategory.{w, max t w v} (Pointed T) where
  homCategory := homCategory
  whiskerLeft f _ _ η := ⟨f.hom ◁ η.1, isCompat_whiskerLeft f η⟩
  whiskerRight η h := ⟨η.1 ▷ h.hom, isCompat_whiskerRight η h⟩
  associator f g h := isoMk (α_ f.hom g.hom h.hom) (isCompat_associator f g h)
  leftUnitor f := isoMk (λ_ f.hom) (isCompat_leftUnitor f)
  rightUnitor f := isoMk (ρ_ f.hom) (isCompat_rightUnitor f)
  whiskerLeft_id f g := Subtype.ext (Bicategory.whiskerLeft_id f.hom g.hom)
  whiskerLeft_comp f _ _ _ η θ := Subtype.ext (Bicategory.whiskerLeft_comp f.hom η.1 θ.1)
  id_whiskerLeft η := Subtype.ext (Bicategory.id_whiskerLeft η.1)
  comp_whiskerLeft f g _ _ η := Subtype.ext (Bicategory.comp_whiskerLeft f.hom g.hom η.1)
  id_whiskerRight f g := Subtype.ext (Bicategory.id_whiskerRight f.hom g.hom)
  comp_whiskerRight η θ i := Subtype.ext (Bicategory.comp_whiskerRight η.1 θ.1 i.hom)
  whiskerRight_id η := Subtype.ext (Bicategory.whiskerRight_id η.1)
  whiskerRight_comp η g h := Subtype.ext (Bicategory.whiskerRight_comp η.1 g.hom h.hom)
  whisker_assoc f _ _ η h := Subtype.ext (Bicategory.whisker_assoc f.hom η.1 h.hom)
  whisker_exchange η θ := Subtype.ext (Bicategory.whisker_exchange η.1 θ.1)
  pentagon f g h i := Subtype.ext (Bicategory.pentagon f.hom g.hom h.hom i.hom)
  triangle f g := Subtype.ext (Bicategory.triangle f.hom g.hom)

variable (T)

/-- The underlying objects. -/
def forget : Pointed T ⥤ᵖ M where
  obj X := X.obj
  map f := f.hom
  map₂ η := η.1
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator f g h := by
    change (α_ f.hom g.hom h.hom).hom = 𝟙 _ ≫ 𝟙 (f.hom ≫ g.hom) ▷ h.hom ≫
      (α_ f.hom g.hom h.hom).hom ≫ f.hom ◁ 𝟙 (g.hom ≫ h.hom) ≫ 𝟙 _
    simp
  map₂_left_unitor f := by
    change (λ_ f.hom).hom = 𝟙 _ ≫ 𝟙 _ ▷ f.hom ≫ (λ_ f.hom).hom
    simp
  map₂_right_unitor f := by
    change (ρ_ f.hom).hom = 𝟙 _ ≫ f.hom ◁ 𝟙 _ ≫ (ρ_ f.hom).hom
    simp

/-- The given 1-morphisms form strong transformations. -/
def ptTrans (g : K) : forget T ⟶ (forget T).comp (T g) where
  app X := X.pt g
  naturality f := f.sq g
  naturality_naturality η := η.2 g
  naturality_id X := by
    change (idSq X g).hom ≫ X.pt g ◁ ((T g).map₂ (𝟙 _) ≫ ((T g).mapId X.obj).hom) =
      (𝟙 (𝟙 X.obj) ▷ X.pt g ≫ (λ_ _).hom ≫ (ρ_ _).inv)
    simp [idSq]
  naturality_comp {X Y Z} f f' := by
    change (compSq f f' g).hom ≫
        X.pt g ◁ ((T g).map₂ (𝟙 _) ≫ ((T g).mapComp f.hom f'.hom).hom) = _
    simp [compSq, sqVPaste]
    change _ = 𝟙 (f.hom ≫ f'.hom) ▷ Z.pt g ≫ _
    rw [id_whiskerRight]
    exact (Category.id_comp _).symm

end Pointed

end HigherFusion.Reduction
