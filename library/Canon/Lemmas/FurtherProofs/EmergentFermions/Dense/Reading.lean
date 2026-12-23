/-
Objects of a bicategory read in another one.
-/
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Readings of objects

Let `K` be a pseudofunctor to `D`, defined on the full sub-bicategory of given objects `R i` of `M`.
A reading of an object `X` of `M` is an object `T` of `D` with functors from the 1-morphisms
`R i ⟶ X` to the 1-morphisms `K i ⟶ T`, compatible with the 1-morphisms between the given objects.
Objects with readings form a bicategory with strict pseudofunctors to `M` and to `D`. Where the
first is an equivalence on 1-morphisms, it turns the second into an extension of `K`.

## Main definitions

* `FurtherProofs.EmergentFermions.ObjectFunctor`: pseudofunctors on given objects.
* `FurtherProofs.EmergentFermions.Reading`: the bicategory of objects with readings.
* `FurtherProofs.EmergentFermions.Reading.source`,
  `FurtherProofs.EmergentFermions.Reading.target`: the pseudofunctors to `M` and to `D`.
* `FurtherProofs.EmergentFermions.Reading.ofObject`: the given objects.
* `FurtherProofs.EmergentFermions.Reading.ofPoint`: the 1-morphisms from the given objects.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u₃

open CategoryTheory Bicategory

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {ι : Type u₃}

/-- A pseudofunctor on the full sub-bicategory of given objects. -/
structure ObjectFunctor (R : ι → M) (D : Type u₂) [Bicategory.{w₂, v₂} D] where
  /-- The values at the objects. -/
  obj : ι → D
  /-- The functors on 1-morphisms. -/
  map (i j : ι) : (R i ⟶ R j) ⥤ (obj i ⟶ obj j)
  /-- The comparison of identities. -/
  mapId (i : ι) : (map i i).obj (𝟙 (R i)) ≅ 𝟙 (obj i)
  /-- The comparison of composites. -/
  mapComp {i j l : ι} (a : R i ⟶ R j) (b : R j ⟶ R l) :
    (map i l).obj (a ≫ b) ≅ (map i j).obj a ≫ (map j l).obj b
  mapComp_naturality_left {i j l : ι} {a a' : R i ⟶ R j} (η : a ⟶ a') (b : R j ⟶ R l) :
    (map i l).map (η ▷ b) ≫ (mapComp a' b).hom =
      (mapComp a b).hom ≫ (map i j).map η ▷ (map j l).obj b
  mapComp_naturality_right {i j l : ι} (a : R i ⟶ R j) {b b' : R j ⟶ R l} (η : b ⟶ b') :
    (map i l).map (a ◁ η) ≫ (mapComp a b').hom =
      (mapComp a b).hom ≫ (map i j).obj a ◁ (map j l).map η
  mapComp_assoc {i j l m : ι} (a : R i ⟶ R j) (b : R j ⟶ R l) (c : R l ⟶ R m) :
    (map i m).map (α_ a b c).hom ≫ (mapComp a (b ≫ c)).hom ≫
        (map i j).obj a ◁ (mapComp b c).hom =
      (mapComp (a ≫ b) c).hom ≫ (mapComp a b).hom ▷ (map l m).obj c ≫ (α_ _ _ _).hom
  mapComp_id_left {i j : ι} (a : R i ⟶ R j) :
    (mapComp (𝟙 (R i)) a).hom ≫ (mapId i).hom ▷ (map i j).obj a ≫ (λ_ _).hom =
      (map i j).map (λ_ a).hom
  mapComp_id_right {i j : ι} (a : R i ⟶ R j) :
    (mapComp a (𝟙 (R j))).hom ≫ (map i j).obj a ◁ (mapId j).hom ≫ (ρ_ _).hom =
      (map i j).map (ρ_ a).hom

attribute [reassoc] ObjectFunctor.mapComp_naturality_left ObjectFunctor.mapComp_naturality_right
  ObjectFunctor.mapComp_assoc ObjectFunctor.mapComp_id_left ObjectFunctor.mapComp_id_right

variable {R : ι → M} (K : ObjectFunctor R D)

/-- An object of `M` with an object of `D` and, for every 1-morphism from a given object to the
first, one to the second. -/
structure Reading where
  /-- The object that is read. -/
  obj : M
  /-- The object in which it is read. -/
  image : D
  /-- The reading of the points. -/
  point (i : ι) : (R i ⟶ obj) ⥤ (K.obj i ⟶ image)
  /-- The action of the 1-morphisms between the given objects. -/
  act {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ obj) :
    (K.map i j).obj a ≫ (point j).obj x ≅ (point i).obj (a ≫ x)
  act_naturality_left {i j : ι} {a b : R i ⟶ R j} (η : a ⟶ b) (x : R j ⟶ obj) :
    (K.map i j).map η ▷ (point j).obj x ≫ (act b x).hom = (act a x).hom ≫ (point i).map (η ▷ x)
  act_naturality_right {i j : ι} (a : R i ⟶ R j) {x y : R j ⟶ obj} (θ : x ⟶ y) :
    (K.map i j).obj a ◁ (point j).map θ ≫ (act a y).hom = (act a x).hom ≫ (point i).map (a ◁ θ)
  act_assoc {i j l : ι} (a : R i ⟶ R j) (b : R j ⟶ R l) (x : R l ⟶ obj) :
    (K.mapComp a b).hom ▷ (point l).obj x ≫ (α_ _ _ _).hom ≫
        (K.map i j).obj a ◁ (act b x).hom ≫ (act a (b ≫ x)).hom =
      (act (a ≫ b) x).hom ≫ (point i).map (α_ a b x).hom

attribute [reassoc] Reading.act_naturality_left Reading.act_naturality_right Reading.act_assoc

namespace Reading

variable {K}

/-- A 1-morphism of objects with readings: 1-morphisms of both objects that agree at the points. -/
structure Hom (P Q : Reading K) where
  /-- The 1-morphism of the objects that are read. -/
  map : P.obj ⟶ Q.obj
  /-- The 1-morphism of their images. -/
  image : P.image ⟶ Q.image
  /-- The comparison at the points. -/
  square {i : ι} (x : R i ⟶ P.obj) : (P.point i).obj x ≫ image ≅ (Q.point i).obj (x ≫ map)
  square_naturality {i : ι} {x y : R i ⟶ P.obj} (η : x ⟶ y) :
    (P.point i).map η ▷ image ≫ (square y).hom = (square x).hom ≫ (Q.point i).map (η ▷ map)
  square_act {i j : ι} (a : R i ⟶ R j) (x : R j ⟶ P.obj) :
    (K.map i j).obj a ◁ (square x).hom ≫ (Q.act a (x ≫ map)).hom =
      (α_ _ _ _).inv ≫ (P.act a x).hom ▷ image ≫ (square (a ≫ x)).hom ≫
        (Q.point i).map (α_ a x map).hom

attribute [reassoc] Hom.square_naturality Hom.square_act

/-- A 2-morphism: 2-morphisms on both sides that agree at the points. -/
@[ext]
structure Cell {P Q : Reading K} (f g : Hom P Q) where
  /-- The 2-morphism of the objects that are read. -/
  map : f.map ⟶ g.map
  /-- The 2-morphism of their images. -/
  image : f.image ⟶ g.image
  comm {i : ι} (x : R i ⟶ P.obj) : (P.point i).obj x ◁ image ≫ (g.square x).hom =
    (f.square x).hom ≫ (Q.point i).map (x ◁ map)

attribute [reassoc] Cell.comm

/-- The identity. -/
@[simps, reducible]
def idHom (P : Reading K) : Hom P P where
  map := 𝟙 P.obj
  image := 𝟙 P.image
  square x := ρ_ _ ≪≫ (P.point _).mapIso (ρ_ x).symm
  square_naturality η := by
    simp [← Functor.map_comp]
  square_act a x := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Bicategory.whiskerLeft_comp,
      Category.assoc, P.act_naturality_right]
    simp [← Functor.map_comp]

/-- Composition. -/
@[simps, reducible]
def compHom {P Q S : Reading K} (f : Hom P Q) (g : Hom Q S) : Hom P S where
  map := f.map ≫ g.map
  image := f.image ≫ g.image
  square x := (α_ _ _ _).symm ≪≫ whiskerRightIso (f.square x) g.image ≪≫ g.square (x ≫ f.map) ≪≫
    (S.point _).mapIso (α_ x f.map g.map)
  square_naturality η := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Functor.mapIso_hom, Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, f.square_naturality,
      comp_whiskerRight_assoc, g.square_naturality_assoc]
    simp [← Functor.map_comp]
  square_act a x := by
    have h := g.square_act a (x ≫ f.map)
    have h' := congrArg (· ▷ g.image) (f.square_act a x)
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Functor.mapIso_hom, Category.assoc,
      Bicategory.whiskerLeft_comp, comp_whiskerRight, S.act_naturality_right] at h h' ⊢
    rw [reassoc_of% h, associator_inv_naturality_middle_assoc, reassoc_of% h',
      g.square_naturality_assoc]
    simp [← Functor.map_comp]

/-- The identity 2-morphism. -/
@[simps, reducible]
def idCell {P Q : Reading K} (f : Hom P Q) : Cell f f where
  map := 𝟙 f.map
  image := 𝟙 f.image
  comm x := by simp

/-- Vertical composition. -/
@[simps, reducible]
def compCell {P Q : Reading K} {f g h : Hom P Q} (s : Cell f g) (t : Cell g h) : Cell f h where
  map := s.map ≫ t.map
  image := s.image ≫ t.image
  comm x := by simp [t.comm, s.comm_assoc]

/-- Whiskering on the left. -/
@[simps, reducible]
def whiskerLeftCell {P Q S : Reading K} (f : Hom P Q) {g h : Hom Q S} (s : Cell g h) :
    Cell (compHom f g) (compHom f h) where
  map := f.map ◁ s.map
  image := f.image ◁ s.image
  comm x := by
    change (P.point _).obj x ◁ f.image ◁ s.image ≫ (α_ _ _ _).inv ≫
        (f.square x).hom ▷ h.image ≫ (h.square (x ≫ f.map)).hom ≫
        (S.point _).map (α_ x f.map h.map).hom =
      ((α_ _ _ _).inv ≫ (f.square x).hom ▷ g.image ≫ (g.square (x ≫ f.map)).hom ≫
        (S.point _).map (α_ x f.map g.map).hom) ≫ (S.point _).map (x ◁ f.map ◁ s.map)
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, s.comm_assoc]
    simp [← Functor.map_comp]

/-- Whiskering on the right. -/
@[simps, reducible]
def whiskerRightCell {P Q S : Reading K} {f g : Hom P Q} (s : Cell f g) (h : Hom Q S) :
    Cell (compHom f h) (compHom g h) where
  map := s.map ▷ h.map
  image := s.image ▷ h.image
  comm x := by
    change (P.point _).obj x ◁ s.image ▷ h.image ≫ (α_ _ _ _).inv ≫
        (g.square x).hom ▷ h.image ≫ (h.square (x ≫ g.map)).hom ≫
        (S.point _).map (α_ x g.map h.map).hom =
      ((α_ _ _ _).inv ≫ (f.square x).hom ▷ h.image ≫ (h.square (x ≫ f.map)).hom ≫
        (S.point _).map (α_ x f.map h.map).hom) ≫ (S.point _).map (x ◁ s.map ▷ h.map)
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, s.comm,
      comp_whiskerRight_assoc, Category.assoc, Category.assoc, Category.assoc,
      h.square_naturality_assoc]
    simp [← Functor.map_comp]

instance : CategoryStruct (Reading K) where
  Hom := Hom
  id := idHom
  comp := compHom

instance (P Q : Reading K) : Category (P ⟶ Q) where
  Hom f g := Cell f g
  id := idCell
  comp := compCell
  id_comp s := Cell.ext (Category.id_comp s.map) (Category.id_comp s.image)
  comp_id s := Cell.ext (Category.comp_id s.map) (Category.comp_id s.image)
  assoc s t u := Cell.ext (Category.assoc s.map t.map u.map)
    (Category.assoc s.image t.image u.image)

/-- An isomorphism from isomorphisms on both sides that agree at the points. -/
def iso {P Q : Reading K} {f g : P ⟶ Q} (e : Hom.map f ≅ Hom.map g)
    (e' : Hom.image f ≅ Hom.image g)
    (h : ∀ {i : ι} (x : R i ⟶ P.obj), (P.point i).obj x ◁ e'.hom ≫ (Hom.square g x).hom =
      (Hom.square f x).hom ≫ (Q.point i).map (x ◁ e.hom)) : f ≅ g where
  hom := ⟨e.hom, e'.hom, h⟩
  inv := ⟨e.inv, e'.inv, fun {i} x ↦ by
    rw [← cancel_epi ((P.point i).obj x ◁ e'.hom), reassoc_of% (h x), ← Functor.map_comp]
    simp⟩
  hom_inv_id := Cell.ext e.hom_inv_id e'.hom_inv_id
  inv_hom_id := Cell.ext e.inv_hom_id e'.inv_hom_id

/-- The associator. -/
def assocIso {P Q S T : Reading K} (f : P ⟶ Q) (g : Q ⟶ S) (h : S ⟶ T) :
    (f ≫ g) ≫ h ≅ f ≫ g ≫ h :=
  iso (f := (f ≫ g) ≫ h) (g := f ≫ g ≫ h) (α_ (Hom.map f) (Hom.map g) (Hom.map h))
    (α_ (Hom.image f) (Hom.image g) (Hom.image h)) (by
      intro i x
      change (P.point _).obj x ◁ (α_ (Hom.image f) (Hom.image g) (Hom.image h)).hom ≫
          (α_ _ _ _).inv ≫ (Hom.square f x).hom ▷ (Hom.image g ≫ Hom.image h) ≫ ((α_ _ _ _).inv ≫
            (Hom.square g (x ≫ Hom.map f)).hom ▷ Hom.image h ≫
              (Hom.square h ((x ≫ Hom.map f) ≫ Hom.map g)).hom ≫
                (T.point _).map (α_ _ _ _).hom) ≫ (T.point _).map (α_ _ _ _).hom =
        ((α_ _ _ _).inv ≫ ((α_ _ _ _).inv ≫ (Hom.square f x).hom ▷ Hom.image g ≫
          (Hom.square g (x ≫ Hom.map f)).hom ≫ (S.point _).map (α_ _ _ _).hom) ▷ Hom.image h ≫
            (Hom.square h (x ≫ Hom.map f ≫ Hom.map g)).hom ≫ (T.point _).map (α_ _ _ _).hom) ≫
              (T.point _).map (x ◁ (α_ (Hom.map f) (Hom.map g) (Hom.map h)).hom)
      simp only [comp_whiskerRight, Category.assoc, Hom.square_naturality_assoc]
      simp [← Functor.map_comp])

/-- The left unitor. -/
def leftUnitorIso {P Q : Reading K} (f : P ⟶ Q) : 𝟙 P ≫ f ≅ f :=
  iso (f := 𝟙 P ≫ f) (g := f) (λ_ (Hom.map f)) (λ_ (Hom.image f)) (by
    intro i x
    change (P.point _).obj x ◁ (λ_ (Hom.image f)).hom ≫ (Hom.square f x).hom =
      ((α_ _ _ _).inv ≫ ((ρ_ _).hom ≫ (P.point _).map (ρ_ x).inv) ▷ Hom.image f ≫
        (Hom.square f (x ≫ 𝟙 P.obj)).hom ≫ (Q.point _).map (α_ _ _ _).hom) ≫
          (Q.point _).map (x ◁ (λ_ (Hom.map f)).hom)
    simp only [comp_whiskerRight, Category.assoc, Hom.square_naturality_assoc]
    simp [← Functor.map_comp])

/-- The right unitor. -/
def rightUnitorIso {P Q : Reading K} (f : P ⟶ Q) : f ≫ 𝟙 Q ≅ f :=
  iso (f := f ≫ 𝟙 Q) (g := f) (ρ_ (Hom.map f)) (ρ_ (Hom.image f)) (by
    intro i x
    change (P.point _).obj x ◁ (ρ_ (Hom.image f)).hom ≫ (Hom.square f x).hom =
      ((α_ _ _ _).inv ≫ (Hom.square f x).hom ▷ 𝟙 _ ≫ ((ρ_ _).hom ≫
        (Q.point _).map (ρ_ (x ≫ Hom.map f)).inv) ≫ (Q.point _).map (α_ _ _ _).hom) ≫
          (Q.point _).map (x ◁ (ρ_ (Hom.map f)).hom)
    simp [← Functor.map_comp])

instance : Bicategory (Reading K) where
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

variable (K) in
/-- The objects that are read. -/
@[simps, reducible]
def source : Reading K ⥤ᵖ M where
  obj P := P.obj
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

variable (K) in
/-- The objects in which they are read. -/
@[simps, reducible]
def target : Reading K ⥤ᵖ D where
  obj P := P.image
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

variable (K) in
/-- The given objects, read in their values. -/
@[simps, reducible]
def ofObject (i : ι) : Reading K where
  obj := R i
  image := K.obj i
  point j := K.map j i
  act a x := (K.mapComp a x).symm
  act_naturality_left η x := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, K.mapComp_naturality_left,
      Iso.inv_hom_id_assoc]
  act_naturality_right a x y θ := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, K.mapComp_naturality_right,
      Iso.inv_hom_id_assoc]
  act_assoc a b x := by
    simp only [Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← reassoc_of% (K.mapComp_assoc a b x)]
    simp

/-- The points of a reading as 1-morphisms from the given objects. -/
@[simps, reducible]
def ofPoint (P : Reading K) {i : ι} (y : R i ⟶ P.obj) : ofObject K i ⟶ P where
  map := y
  image := (P.point i).obj y
  square x := P.act x y
  square_naturality η := P.act_naturality_left η y
  square_act {l j} a (x : R j ⟶ R i) := by
    change (K.map l j).obj a ◁ (P.act x y).hom ≫ (P.act a (x ≫ y)).hom =
      (α_ _ _ _).inv ≫ (K.mapComp a x).inv ▷ (P.point i).obj y ≫ (P.act (a ≫ x) y).hom ≫
        (P.point l).map (α_ a x y).hom
    rw [← P.act_assoc a x y]
    simp

end Reading

end FurtherProofs.EmergentFermions

end
