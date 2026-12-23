import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary

/-!
# Lax functors with invertible units

A lax functor between bicategories whose unit 2-morphisms are invertible is isomorphic to a strictly
unitary one: the 1-morphisms of the identities are replaced by identities.

## Main results

* `Published3.Links.NormalLax.normalize`: the strictly unitary lax functor.
* `Published3.Links.NormalLax.mapIso`: the invertible 2-morphisms between the two.
-/

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Published3.Links.NormalLax

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (L : B ⥤ᴸ D)

/-- A 1-morphism isomorphic to that of the functor. -/
def Cell (s : Σ a b : B, a ⟶ b) : Type (max v₂ w₂) :=
  Σ A : L.obj s.1 ⟶ L.obj s.2.1, A ≅ L.map s.2.2

variable [∀ a, IsIso (L.mapId a)]

/-- The identity 1-morphism, for the 1-morphism of an identity. -/
noncomputable def idCell (a : B) : Cell L ⟨a, a, 𝟙 a⟩ :=
  ⟨𝟙 _, asIso (L.mapId a)⟩

open Classical in
/-- The 1-morphism of an identity is replaced by the identity, and all others are kept. -/
noncomputable def cell (s : Σ a b : B, a ⟶ b) : Cell L s :=
  if h : ∃ a, (⟨a, a, 𝟙 a⟩ : Σ a b : B, a ⟶ b) = s then h.choose_spec ▸ idCell L h.choose
  else ⟨L.map s.2.2, Iso.refl _⟩

/-- The choice at an identity. -/
theorem cell_id (a : B) : cell L ⟨a, a, 𝟙 a⟩ = idCell L a := by
  have h : ∃ a', (⟨a', a', 𝟙 a'⟩ : Σ a b : B, a ⟶ b) = ⟨a, a, 𝟙 a⟩ := ⟨a, rfl⟩
  have key : ∀ (a' : B) (e : (⟨a', a', 𝟙 a'⟩ : Σ a b : B, a ⟶ b) = ⟨a, a, 𝟙 a⟩),
      (e ▸ idCell L a' : Cell L ⟨a, a, 𝟙 a⟩) = idCell L a := fun a' e => by
    obtain rfl : a' = a := congrArg Sigma.fst e
    rfl
  exact (dif_pos h).trans (key _ _)

/-- The 1-morphisms of the strictly unitary functor. -/
noncomputable def map {a b : B} (f : a ⟶ b) : L.obj a ⟶ L.obj b :=
  (cell L ⟨a, b, f⟩).1

/-- They are isomorphic to those of the functor. -/
noncomputable def mapIso {a b : B} (f : a ⟶ b) : map L f ≅ L.map f :=
  (cell L ⟨a, b, f⟩).2

/-- The 1-morphism of an identity is the identity. -/
theorem map_id (a : B) : map L (𝟙 a) = 𝟙 (L.obj a) :=
  congrArg Sigma.fst (cell_id L a)

/-- The isomorphism at an identity is the unit of the functor. -/
theorem eqToHom_mapIso_id (a : B) :
    eqToHom (map_id L a).symm ≫ (mapIso L (𝟙 a)).hom = L.mapId a := by
  have key : ∀ s : Cell L ⟨a, a, 𝟙 a⟩, ∀ e : s = idCell L a,
      eqToHom (congrArg Sigma.fst e).symm ≫ s.2.hom = L.mapId a := fun s e => by
    subst e
    exact Category.id_comp _
  exact key _ (cell_id L a)

/-- The comparison 2-morphisms of the strictly unitary functor. -/
noncomputable def mapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    map L f ≫ map L g ⟶ map L (f ≫ g) :=
  (mapIso L f).hom ▷ map L g ≫ L.map f ◁ (mapIso L g).hom ≫ L.mapComp f g ≫
    (mapIso L (f ≫ g)).inv

/-- The comparison 2-morphisms of the two functors correspond. -/
theorem mapComp_mapIso_hom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    mapComp L f g ≫ (mapIso L (f ≫ g)).hom =
      (mapIso L f).hom ▷ map L g ≫ L.map f ◁ (mapIso L g).hom ≫ L.mapComp f g := by
  simp [mapComp]

/-- An identification of 1-morphisms, composed with a 1-morphism. -/
theorem eqToHom_whiskerRight {a b c : D} {f f' : a ⟶ b} (h : f = f') (g : b ⟶ c) :
    eqToHom (congrArg (· ≫ g) h) = eqToHom h ▷ g := by
  subst h
  simp

/-- A 1-morphism, composed with an identification of 1-morphisms. -/
theorem whiskerLeft_eqToHom {a b c : D} (f : a ⟶ b) {g g' : b ⟶ c} (h : g = g') :
    eqToHom (congrArg (f ≫ ·) h) = f ◁ eqToHom h := by
  subst h
  simp

/-- Three 2-morphisms side by side, composed in two ways. -/
theorem whisker_assoc {a b c d : D} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} (η : f ⟶ f')
    (θ : g ⟶ g') (ζ : h ⟶ h') :
    (η ▷ g ≫ f' ◁ θ) ▷ h ≫ (f' ≫ g') ◁ ζ ≫ (α_ f' g' h').hom =
      (α_ f g h).hom ≫ f ◁ (θ ▷ h ≫ g' ◁ ζ) ≫ η ▷ (g' ≫ h') := by
  rw [whisker_exchange]
  simp

/-- **Strictly unitary lax functors.** The strictly unitary lax functor of a lax functor with
invertible units. -/
noncomputable def normalize : StrictlyUnitaryLaxFunctor B D := .mk'
  { obj := L.obj
    map := map L
    map_id := map_id L
    map₂ η := (mapIso L _).hom ≫ L.map₂ η ≫ (mapIso L _).inv
    map₂_id f := by simp
    map₂_comp η θ := by simp
    mapComp := mapComp L
    mapComp_naturality_left η g := by
      simp [mapComp, whisker_exchange_assoc]
    mapComp_naturality_right f g g' η := by
      simp [mapComp, whisker_exchange_assoc]
    map₂_leftUnitor f := by
      rw [eqToHom_whiskerRight (map_id L _).symm (map L f), mapComp, ← comp_whiskerRight_assoc,
        eqToHom_mapIso_id, ← whisker_exchange_assoc]
      simp
    map₂_rightUnitor {a b} f := by
      have h : eqToHom (congrArg (map L f ≫ ·) (map_id L b).symm) ≫
          (mapIso L f).hom ▷ map L (𝟙 b) ≫ L.map f ◁ (mapIso L (𝟙 b)).hom =
          (mapIso L f).hom ▷ 𝟙 _ ≫ L.map f ◁ L.mapId b := by
        rw [whiskerLeft_eqToHom (map L f) (map_id L b).symm, whisker_exchange_assoc,
          ← whiskerLeft_comp, eqToHom_mapIso_id]
      rw [mapComp, reassoc_of% h]
      simp
    map₂_associator f g h := by
      have key := whisker_assoc (mapIso L f).hom (mapIso L g).hom (mapIso L h).hom
      have e₁ : mapComp L f g ▷ map L h ≫ (mapIso L (f ≫ g)).hom ▷ map L h ≫
          L.map (f ≫ g) ◁ (mapIso L h).hom =
          ((mapIso L f).hom ▷ map L g ≫ L.map f ◁ (mapIso L g).hom) ▷ map L h ≫
            (L.map f ≫ L.map g) ◁ (mapIso L h).hom ≫ L.mapComp f g ▷ L.map h := by
        rw [whisker_exchange, mapComp]
        simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
      have e₂ : map L f ◁ mapComp L g h ≫ (mapIso L f).hom ▷ map L (g ≫ h) ≫
          L.map f ◁ (mapIso L (g ≫ h)).hom =
          map L f ◁ ((mapIso L g).hom ▷ map L h ≫ L.map g ◁ (mapIso L h).hom) ≫
            (mapIso L f).hom ▷ (L.map g ≫ L.map h) ≫ L.map f ◁ L.mapComp g h := by
        rw [← whisker_exchange (mapIso L f).hom (mapIso L (g ≫ h)).hom,
          ← whisker_exchange (mapIso L f).hom (L.mapComp g h), mapComp]
        simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]
      show mapComp L f g ▷ map L h ≫ ((mapIso L (f ≫ g)).hom ▷ map L h ≫
        L.map (f ≫ g) ◁ (mapIso L h).hom ≫ L.mapComp (f ≫ g) h ≫ (mapIso L ((f ≫ g) ≫ h)).inv) ≫
          (mapIso L ((f ≫ g) ≫ h)).hom ≫ L.map₂ (α_ f g h).hom ≫ (mapIso L (f ≫ g ≫ h)).inv =
        (α_ (map L f) (map L g) (map L h)).hom ≫ map L f ◁ mapComp L g h ≫
          (mapIso L f).hom ▷ map L (g ≫ h) ≫ L.map f ◁ (mapIso L (g ≫ h)).hom ≫
            L.mapComp f (g ≫ h) ≫ (mapIso L (f ≫ g ≫ h)).inv
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% e₁, reassoc_of% e₂, L.map₂_associator_assoc]
      simp only [← Category.assoc] at key ⊢
      rw [← key] }

end Published3.Links.NormalLax
