/-
Restriction of transformations from matched retracts to images.
-/
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.MatchedRetract

/-!
# Images as matched retracts

The images of a 1-morphism under `H` and under `K` are matched retracts. So a transformation on the
bicategory of matched retracts restricts to one from `K` to a composite with `H`, and it carries the
comparison.

## Main definitions

* `FurtherProofs.EmergentFermions.Matched.ofMap`: the images of a 1-morphism.
* `FurtherProofs.EmergentFermions.Matched.restrict`: the restriction.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.Matched

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {H : A ⥤ᵖ M} {K : A ⥤ᵖ D} {β : ImageComparison H K}

variable (β) in
/-- The images of a 1-morphism. -/
@[simps, reducible]
def ofMap {a b : A} (f : a ⟶ b) : (⟨a⟩ : Matched β) ⟶ ⟨b⟩ where
  map := H.map f
  image := K.map f
  mid := f
  retract := .refl _
  retract' := .refl _
  comm := by simp [stretch]

/-- The 2-morphisms between the images of two 1-morphisms. -/
@[simps, reducible]
def ofCell {a b : A} {f g : a ⟶ b} (φ : H.map f ⟶ H.map g) : ofMap β f ⟶ ofMap β g where
  map := φ
  image := β.equiv f g φ
  comm := by simp [stretch]

variable (β) in
/-- The image of an identity. -/
@[simps, reducible]
def ofId (a : A) : ofMap β (𝟙 a) ⟶ 𝟙 (⟨a⟩ : Matched β) where
  map := (H.mapId a).hom
  image := (K.mapId a).hom
  comm := by
    change β.equiv (𝟙 a) (𝟙 a) (𝟙 _ ≫ (H.mapId a).hom ≫ (H.mapId a).inv) =
      𝟙 _ ≫ (K.mapId a).hom ≫ (K.mapId a).inv
    simp

variable (β) in
/-- The image of a composite. -/
@[simps, reducible]
def ofComp {a b c : A} (f : a ⟶ b) (g : b ⟶ c) : ofMap β (f ≫ g) ⟶ ofMap β f ≫ ofMap β g where
  map := (H.mapComp f g).hom
  image := (K.mapComp f g).hom
  comm := by
    change β.equiv (f ≫ g) (f ≫ g) (𝟙 _ ≫ (H.mapComp f g).hom ≫ 𝟙 _ ▷ H.map g ≫
        H.map f ◁ 𝟙 _ ≫ (H.mapComp f g).inv) =
      𝟙 _ ≫ (K.mapComp f g).hom ≫ 𝟙 _ ▷ K.map g ≫ K.map f ◁ 𝟙 _ ≫ (K.mapComp f g).inv
    simp

variable {G : M ⥤ᵖ D} (τ : target β ⟶ (source β).comp G)

/-- The components of a transformation. -/
def appAt (a : A) : K.obj a ⟶ G.obj (H.obj a) := τ.app ⟨a⟩

/-- The naturality of a transformation. -/
def natAt {a b : A} (x : (⟨a⟩ : Matched β) ⟶ ⟨b⟩) :
    Hom.image x ≫ appAt τ b ≅ appAt τ a ≫ G.map (Hom.map x) :=
  τ.naturality x

theorem natAt_naturality {a b : A} {x y : (⟨a⟩ : Matched β) ⟶ ⟨b⟩} (s : x ⟶ y) :
    Cell.image s ▷ appAt τ b ≫ (natAt τ y).hom =
      (natAt τ x).hom ≫ appAt τ a ◁ G.map₂ (Cell.map s) :=
  τ.naturality_naturality s

private theorem cancel_id {X Y X' Y' : D} {t : X ⟶ Y} {t' : X' ⟶ Y'} {u : X ⟶ X'}
    {v v' : Y ⟶ Y'} {n : u ≫ t' ⟶ t ≫ v} {i : v ⟶ v} {m : v ⟶ v'} {j : u ⟶ u}
    {R : u ≫ t' ⟶ t ≫ v'} (hi : i = 𝟙 v) (hj : j = 𝟙 u) (h : n ≫ t ◁ (i ≫ m) = j ▷ t' ≫ R) :
    n ≫ t ◁ m = R := by
  subst hi hj
  simpa using h

theorem natAt_id (a : A) : (natAt τ (𝟙 (⟨a⟩ : Matched β))).hom ≫
    appAt τ a ◁ (G.mapId (H.obj a)).hom = (λ_ _).hom ≫ (ρ_ _).inv :=
  cancel_id (G.map₂_id _) rfl (τ.naturality_id ⟨a⟩)

theorem natAt_comp {a b c : A} (x : (⟨a⟩ : Matched β) ⟶ ⟨b⟩) (y : (⟨b⟩ : Matched β) ⟶ ⟨c⟩) :
    (natAt τ (x ≫ y)).hom ≫ appAt τ a ◁ (G.mapComp (Hom.map x) (Hom.map y)).hom =
      (α_ _ _ _).hom ≫ Hom.image x ◁ (natAt τ y).hom ≫ (α_ _ _ _).inv ≫
        (natAt τ x).hom ▷ G.map (Hom.map y) ≫ (α_ _ _ _).hom :=
  cancel_id (G.map₂_id _) rfl (τ.naturality_comp x y)

/-- A transformation on the images. -/
def restrict : K ⟶ H.comp G where
  app a := appAt τ a
  naturality f := natAt τ (ofMap β f)
  naturality_naturality η := by
    rw [← β.map₂ η]
    exact natAt_naturality τ (ofCell (β := β) (H.map₂ η))
  naturality_id a := by
    change (natAt τ (ofMap β (𝟙 a))).hom ≫
      appAt τ a ◁ (G.map₂ (H.mapId a).hom ≫ (G.mapId (H.obj a)).hom) = _
    have h := natAt_naturality τ (ofId β a)
    rw [Bicategory.whiskerLeft_comp, ← reassoc_of% h, natAt_id]
    rfl
  naturality_comp {a b c} f g := by
    change (natAt τ (ofMap β (f ≫ g))).hom ≫ appAt τ a ◁ (G.map₂ (H.mapComp f g).hom ≫
      (G.mapComp (H.map f) (H.map g)).hom) = _
    have h := natAt_naturality τ (ofComp β f g)
    have h' := natAt_comp τ (ofMap β f) (ofMap β g)
    rw [Bicategory.whiskerLeft_comp, ← reassoc_of% h, h']
    rfl

/-- The restriction carries the comparison. -/
theorem restrict_overCell {a b : A} {f g : a ⟶ b} (φ : H.map f ⟶ H.map g) :
    G.OverCell ((restrict τ).naturality f) ((restrict τ).naturality g) (β.equiv f g φ) φ :=
  τ.naturality_naturality (ofCell (β := β) φ)

end FurtherProofs.EmergentFermions.Matched

end
