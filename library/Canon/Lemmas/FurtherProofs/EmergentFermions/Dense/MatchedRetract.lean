/-
Retracts of images of two pseudofunctors that correspond.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Comparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.ImageRetract

/-!
# Matched retracts

Let `H` and `K` be pseudofunctors out of `A` with a comparison of the 2-morphisms between their
images. A matched retract is a retract of an image under `H` with a retract of the image of the same
1-morphism under `K` that has the corresponding idempotent. Matched retracts form a bicategory with
strict pseudofunctors to both targets. The first is fully faithful on 2-morphisms.

## Main definitions

* `FurtherProofs.EmergentFermions.Matched`: the bicategory of matched retracts.
* `FurtherProofs.EmergentFermions.Matched.source`,
  `FurtherProofs.EmergentFermions.Matched.target`: the pseudofunctors.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {H : A ⥤ᵖ M} {K : A ⥤ᵖ D}

/-- The comparison of identities. -/
@[simp]
theorem ImageComparison.equiv_id (β : ImageComparison H K) {a b : A} (f : a ⟶ b) :
    β.equiv f f (𝟙 (H.map f)) = 𝟙 (K.map f) := by
  simpa using β.map₂ (𝟙 f)

/-- The objects of `A`, as objects of the bicategory of matched retracts. -/
structure Matched (β : ImageComparison H K) where
  /-- The object. -/
  obj : A

namespace Matched

variable {β : ImageComparison H K}

/-- Retracts of two images of a 1-morphism with corresponding idempotents. -/
structure Hom (a b : Matched β) where
  /-- The 1-morphism between the images under `H`. -/
  map : H.obj a.obj ⟶ H.obj b.obj
  /-- The 1-morphism between the images under `K`. -/
  image : K.obj a.obj ⟶ K.obj b.obj
  /-- The 1-morphism whose images contain them. -/
  mid : a.obj ⟶ b.obj
  /-- The first retract. -/
  retract : Retract map (H.map mid)
  /-- The second retract. -/
  retract' : Retract image (K.map mid)
  comm : β.equiv mid mid (stretch retract retract (𝟙 map)) = stretch retract' retract' (𝟙 image)

/-- A 2-morphism: 2-morphisms on both sides that correspond. -/
@[ext]
structure Cell {a b : Matched β} (f g : Hom a b) where
  /-- The 2-morphism on the first side. -/
  map : f.map ⟶ g.map
  /-- The 2-morphism on the second side. -/
  image : f.image ⟶ g.image
  comm : β.equiv f.mid g.mid (stretch f.retract g.retract map) =
    stretch f.retract' g.retract' image

/-- The identity. -/
@[simps, reducible]
def idHom (a : Matched β) : Hom a a where
  map := 𝟙 (H.obj a.obj)
  image := 𝟙 (K.obj a.obj)
  mid := 𝟙 a.obj
  retract := idRetract H a.obj
  retract' := idRetract K a.obj
  comm := by simp [stretch]

/-- Composition. -/
@[simps, reducible]
def compHom {a b c : Matched β} (f : Hom a b) (g : Hom b c) : Hom a c where
  map := f.map ≫ g.map
  image := f.image ≫ g.image
  mid := f.mid ≫ g.mid
  retract := compRetract f.retract g.retract
  retract' := compRetract f.retract' g.retract'
  comm := by
    rw [← Bicategory.whiskerLeft_id, ← Bicategory.whiskerLeft_id, stretch_whiskerLeft,
      stretch_whiskerLeft, β.comp, β.whiskerLeft, β.whiskerRight, f.comm, g.comm]

/-- The identity 2-morphism. -/
@[simps, reducible]
def idCell {a b : Matched β} (f : Hom a b) : Cell f f where
  map := 𝟙 f.map
  image := 𝟙 f.image
  comm := f.comm

/-- Vertical composition. -/
@[simps, reducible]
def compCell {a b : Matched β} {f g h : Hom a b} (s : Cell f g) (t : Cell g h) : Cell f h where
  map := s.map ≫ t.map
  image := s.image ≫ t.image
  comm := by
    rw [← stretch_comp _ g.retract, ← stretch_comp _ g.retract', β.comp, s.comm, t.comm]

/-- Whiskering on the left. -/
@[simps, reducible]
def whiskerLeftCell {a b c : Matched β} (f : Hom a b) {g h : Hom b c} (s : Cell g h) :
    Cell (compHom f g) (compHom f h) where
  map := f.map ◁ s.map
  image := f.image ◁ s.image
  comm := by
    rw [stretch_whiskerLeft, stretch_whiskerLeft, β.comp, β.whiskerLeft, β.whiskerRight, f.comm,
      s.comm]

/-- Whiskering on the right. -/
@[simps, reducible]
def whiskerRightCell {a b c : Matched β} {f g : Hom a b} (s : Cell f g) (h : Hom b c) :
    Cell (compHom f h) (compHom g h) where
  map := s.map ▷ h.map
  image := s.image ▷ h.image
  comm := by
    rw [stretch_whiskerRight, stretch_whiskerRight, β.comp, β.whiskerLeft, β.whiskerRight, h.comm,
      s.comm]

instance : CategoryStruct (Matched β) where
  Hom := Hom
  id := idHom
  comp := compHom

instance (a b : Matched β) : Category (a ⟶ b) where
  Hom f g := Cell f g
  id := idCell
  comp := compCell
  id_comp s := Cell.ext (Category.id_comp s.map) (Category.id_comp s.image)
  comp_id s := Cell.ext (Category.comp_id s.map) (Category.comp_id s.image)
  assoc s t u := Cell.ext (Category.assoc s.map t.map u.map)
    (Category.assoc s.image t.image u.image)

theorem comm_of_map₂ {a b : Matched β} {f g : Hom a b} {φ : f.map ⟶ g.map}
    {ψ : f.image ⟶ g.image} (η : f.mid ⟶ g.mid)
    (h : φ ≫ g.retract.i = f.retract.i ≫ H.map₂ η)
    (h' : ψ ≫ g.retract'.i = f.retract'.i ≫ K.map₂ η) :
    β.equiv f.mid g.mid (stretch f.retract g.retract φ) =
      stretch f.retract' g.retract' ψ := by
  have e : stretch f.retract g.retract φ = stretch f.retract f.retract (𝟙 _) ≫ H.map₂ η := by
    simp [stretch, h]
  have e' : stretch f.retract' g.retract' ψ =
      stretch f.retract' f.retract' (𝟙 _) ≫ K.map₂ η := by
    simp [stretch, h']
  rw [e, e', β.comp, β.map₂, f.comm]

/-- An isomorphism from corresponding isomorphisms on both sides. -/
def iso {a b : Matched β} {f g : a ⟶ b} (e : Hom.map f ≅ Hom.map g)
    (e' : Hom.image f ≅ Hom.image g)
    (h : β.equiv (Hom.mid f) (Hom.mid g) (stretch (Hom.retract f) (Hom.retract g) e.hom) =
      stretch (Hom.retract' f) (Hom.retract' g) e'.hom) : f ≅ g where
  hom := ⟨e.hom, e'.hom, h⟩
  inv := ⟨e.inv, e'.inv, calc
    β.equiv _ _ (stretch (Hom.retract g) (Hom.retract f) e.inv) =
        β.equiv _ _ (stretch (Hom.retract g) (Hom.retract f) e.inv) ≫
          stretch (Hom.retract' f) (Hom.retract' f) (𝟙 (Hom.image f)) := by
      rw [← Hom.comm f, ← β.comp, stretch_comp, Category.comp_id]
    _ = stretch (Hom.retract' g) (Hom.retract' f) e'.inv := by
      rw [← e'.hom_inv_id, ← stretch_comp _ (Hom.retract' g), ← h, ← Category.assoc, ← β.comp,
        stretch_comp, e.inv_hom_id, Hom.comm g, stretch_comp, Category.id_comp]⟩
  hom_inv_id := Cell.ext e.hom_inv_id e'.hom_inv_id
  inv_hom_id := Cell.ext e.inv_hom_id e'.inv_hom_id

/-- The associator. -/
def assocIso {a b c d : Matched β} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (f ≫ g) ≫ h ≅ f ≫ g ≫ h :=
  iso (f := (f ≫ g) ≫ h) (g := f ≫ g ≫ h) (α_ (Hom.map f) (Hom.map g) (Hom.map h))
    (α_ (Hom.image f) (Hom.image g) (Hom.image h))
    (comm_of_map₂ (α_ (Hom.mid f) (Hom.mid g) (Hom.mid h)).hom (associator_hom_comp_i _ _ _)
      (associator_hom_comp_i _ _ _))

/-- The left unitor. -/
def leftUnitorIso {a b : Matched β} (f : a ⟶ b) : 𝟙 a ≫ f ≅ f :=
  iso (f := 𝟙 a ≫ f) (g := f) (λ_ (Hom.map f)) (λ_ (Hom.image f))
    (comm_of_map₂ (λ_ (Hom.mid f)).hom (leftUnitor_hom_comp_i _) (leftUnitor_hom_comp_i _))

/-- The right unitor. -/
def rightUnitorIso {a b : Matched β} (f : a ⟶ b) : f ≫ 𝟙 b ≅ f :=
  iso (f := f ≫ 𝟙 b) (g := f) (ρ_ (Hom.map f)) (ρ_ (Hom.image f))
    (comm_of_map₂ (ρ_ (Hom.mid f)).hom (rightUnitor_hom_comp_i _) (rightUnitor_hom_comp_i _))

instance : Bicategory (Matched β) where
  whiskerLeft f _ _ s := whiskerLeftCell f s
  whiskerRight s h := whiskerRightCell s h
  associator f g h := assocIso f g h
  leftUnitor f := leftUnitorIso f
  rightUnitor f := rightUnitorIso f
  whiskerLeft_id f g := Cell.ext (whiskerLeft_id f.map g.map) (whiskerLeft_id f.image g.image)
  whiskerLeft_comp f _ _ _ s t := Cell.ext (whiskerLeft_comp f.map (Cell.map s) (Cell.map t))
    (whiskerLeft_comp f.image (Cell.image s) (Cell.image t))
  id_whiskerLeft s := Cell.ext (id_whiskerLeft (Cell.map s)) (id_whiskerLeft (Cell.image s))
  comp_whiskerLeft f g _ _ s := Cell.ext (comp_whiskerLeft f.map g.map (Cell.map s))
    (comp_whiskerLeft f.image g.image (Cell.image s))
  id_whiskerRight f g := Cell.ext (id_whiskerRight f.map g.map) (id_whiskerRight f.image g.image)
  comp_whiskerRight s t h := Cell.ext (comp_whiskerRight (Cell.map s) (Cell.map t) h.map)
    (comp_whiskerRight (Cell.image s) (Cell.image t) h.image)
  whiskerRight_id s := Cell.ext (whiskerRight_id (Cell.map s)) (whiskerRight_id (Cell.image s))
  whiskerRight_comp s g h := Cell.ext (whiskerRight_comp (Cell.map s) g.map h.map)
    (whiskerRight_comp (Cell.image s) g.image h.image)
  whisker_assoc f _ _ s h := Cell.ext (whisker_assoc f.map (Cell.map s) h.map)
    (whisker_assoc f.image (Cell.image s) h.image)
  whisker_exchange s t := Cell.ext (whisker_exchange (Cell.map s) (Cell.map t))
    (whisker_exchange (Cell.image s) (Cell.image t))
  pentagon f g h l := Cell.ext (pentagon f.map g.map h.map l.map)
    (pentagon f.image g.image h.image l.image)
  triangle f g := Cell.ext (triangle f.map g.map) (triangle f.image g.image)

variable (β) in
/-- The retracts of the images under `H`. -/
@[simps, reducible]
def source : Matched β ⥤ᵖ M where
  obj a := H.obj a.obj
  map f := Hom.map f
  map₂ s := Cell.map s
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left f _ _ s := by
    change Hom.map f ◁ Cell.map s = 𝟙 _ ≫ Hom.map f ◁ Cell.map s ≫ 𝟙 _
    simp
  map₂_whisker_right s h := by
    change Cell.map s ▷ Hom.map h = 𝟙 _ ≫ Cell.map s ▷ Hom.map h ≫ 𝟙 _
    simp
  map₂_associator f g h := by
    change (α_ (Hom.map f) (Hom.map g) (Hom.map h)).hom = 𝟙 _ ≫ 𝟙 _ ▷ Hom.map h ≫
      (α_ (Hom.map f) (Hom.map g) (Hom.map h)).hom ≫ Hom.map f ◁ 𝟙 _ ≫ 𝟙 _
    simp
  map₂_left_unitor f := by
    change (λ_ (Hom.map f)).hom = 𝟙 _ ≫ 𝟙 _ ▷ Hom.map f ≫ (λ_ (Hom.map f)).hom
    simp
  map₂_right_unitor f := by
    change (ρ_ (Hom.map f)).hom = 𝟙 _ ≫ Hom.map f ◁ 𝟙 _ ≫ (ρ_ (Hom.map f)).hom
    simp

variable (β) in
/-- The retracts of the images under `K`. -/
@[simps, reducible]
def target : Matched β ⥤ᵖ D where
  obj a := K.obj a.obj
  map f := Hom.image f
  map₂ s := Cell.image s
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left f _ _ s := by
    change Hom.image f ◁ Cell.image s = 𝟙 _ ≫ Hom.image f ◁ Cell.image s ≫ 𝟙 _
    simp
  map₂_whisker_right s h := by
    change Cell.image s ▷ Hom.image h = 𝟙 _ ≫ Cell.image s ▷ Hom.image h ≫ 𝟙 _
    simp
  map₂_associator f g h := by
    change (α_ (Hom.image f) (Hom.image g) (Hom.image h)).hom = 𝟙 _ ≫ 𝟙 _ ▷ Hom.image h ≫
      (α_ (Hom.image f) (Hom.image g) (Hom.image h)).hom ≫ Hom.image f ◁ 𝟙 _ ≫ 𝟙 _
    simp
  map₂_left_unitor f := by
    change (λ_ (Hom.image f)).hom = 𝟙 _ ≫ 𝟙 _ ▷ Hom.image f ≫ (λ_ (Hom.image f)).hom
    simp
  map₂_right_unitor f := by
    change (ρ_ (Hom.image f)).hom = 𝟙 _ ≫ Hom.image f ◁ 𝟙 _ ≫ (ρ_ (Hom.image f)).hom
    simp

end Matched

end FurtherProofs.EmergentFermions

end
