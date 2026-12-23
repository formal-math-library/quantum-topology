import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Ext

/-!
# Strict transformations of diagrams of 2-categories

## Main definitions

* `Cells.mapFun`: the homomorphism of universal monoids of a strict 2-functor;
* `TwoDiagram.Mor r D E`: strict transformations to `E` from the restriction of `D` along `r`.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs

open GrayCategories (arr arr_comp cell_eq_iff)

namespace Cells

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)

/-- The homomorphism of a strict 2-functor. -/
def mapFun : Cells B →* Cells C :=
  lift (fun {a b _ _} η => cell ((Φ.map a b).map η))
    (fun η θ => by rw [CategoryTheory.Functor.map_comp, cell_comp])
    (fun f => by rw [CategoryTheory.Functor.map_id, cell_id])

variable {a b c : B}

theorem mapFun_cell {f g : a ⟶ b} (η : f ⟶ g) : mapFun Φ (cell η) = cell ((Φ.map a b).map η) := rfl

theorem mapFun_left (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    mapFun Φ (left f (cell η)) = left ((Φ.map a b).obj f) (cell ((Φ.map b c).map η)) := by
  rw [left_cell, left_cell, mapFun_cell, Φ.map_whiskerLeft, cell_comp, cell_comp, cell_eqToHom,
    cell_eqToHom, one_mul, mul_one]

theorem mapFun_right (g : b ⟶ c) {f f' : a ⟶ b} (η : f ⟶ f') :
    mapFun Φ (right g (cell η)) = right ((Φ.map b c).obj g) (cell ((Φ.map a b).map η)) := by
  rw [right_cell, right_cell, mapFun_cell, Φ.map_whiskerRight, cell_comp, cell_comp, cell_eqToHom,
    cell_eqToHom, one_mul, mul_one]

end Cells

namespace CoherentSections

open Cells

variable {k : Type w} [Field k] {P Q : Type u} [SmallCategory P] [SmallCategory Q]

/-- The image of an equivalence under a strict 2-functor. -/
theorem isEquivalence_map {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
    {a b : B} {f : a ⟶ b} (h : Bicategory.IsEquivalence f) :
    Bicategory.IsEquivalence ((Φ.map a b).obj f) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨(Φ.map b a).obj g,
    ⟨eqToIso (Φ.map_id a).symm ≪≫ (Φ.map a a).mapIso η ≪≫ eqToIso (Φ.map_comp f g)⟩,
    ⟨eqToIso (Φ.map_comp g f).symm ≪≫ (Φ.map b b).mapIso ε ≪≫ eqToIso (Φ.map_id b)⟩⟩

namespace TwoDiagram

section

variable (D : TwoDiagram.{w, u} k P) {p q : P} (u : p ⟶ q) {a b c : D.cat p}

theorem mapFun_fn_cell {f g : a ⟶ b} (η : f ⟶ g) :
    mapFun (D.fn u) (cell η) = cell (D.act₂ u η) := rfl

theorem mapFun_fn_left (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    mapFun (D.fn u) (left f (cell η)) = left (D.act u f) (cell (D.act₂ u η)) :=
  mapFun_left _ _ _

theorem mapFun_fn_right (g : b ⟶ c) {f f' : a ⟶ b} (η : f ⟶ f') :
    mapFun (D.fn u) (right g (cell η)) = right (D.act u g) (cell (D.act₂ u η)) :=
  mapFun_right _ _ _

end

/-- A strict transformation to a diagram from the restriction of another one. -/
structure Mor (r : Q ⥤ P) (D : TwoDiagram.{w, u} k P) (E : TwoDiagram.{w, u} k Q) where
  /-- The maps of objects. -/
  onObj (q : Q) : D.cat (r.obj q) → E.cat q
  /-- The 2-functors. -/
  fn (q : Q) : LinearTwoFun (D.cat (r.obj q)) (E.cat q) (onObj q)
  /-- They are natural. -/
  natural {q q' : Q} (u : q ⟶ q') {a b : D.cat (r.obj q)} {f g : a ⟶ b} (η : f ⟶ g) :
    GrayCategories.cell (((fn q').map _ _).map (D.act₂ (r.map u) η)) =
      GrayCategories.cell (E.act₂ u (((fn q).map a b).map η))

namespace Mor

variable {r : Q ⥤ P} {D : TwoDiagram.{w, u} k P} {E : TwoDiagram.{w, u} k Q} (m : Mor r D E)
  {q q' q'' : Q}

theorem onObj_natural (u : q ⟶ q') (a : D.cat (r.obj q)) :
    E.onObj u (m.onObj q a) = m.onObj q' (D.onObj (r.map u) a) :=
  (cell_eq_iff.1 (m.natural u (𝟙 (𝟙 a)))).1.symm

/-- The image of a 1-morphism. -/
def app (q : Q) {a b : D.cat (r.obj q)} (f : a ⟶ b) : m.onObj q a ⟶ m.onObj q b :=
  ((m.fn q).map a b).obj f

/-- The image of an isomorphism of 1-morphisms. -/
def appIso (q : Q) {a b : D.cat (r.obj q)} {f g : a ⟶ b} (η : f ≅ g) : m.app q f ≅ m.app q g :=
  ((m.fn q).map a b).mapIso η

variable {a b c : D.cat (r.obj q)}

theorem app_comp (f : a ⟶ b) (g : b ⟶ c) : m.app q (f ≫ g) = m.app q f ≫ m.app q g :=
  (m.fn q).map_comp f g

theorem arr_natural (u : q ⟶ q') (f : a ⟶ b) :
    arr (m.app q' (D.act (r.map u) f)) = arr (E.act u (m.app q f)) := by
  have h := m.natural u (𝟙 f)
  rwa [CategoryTheory.Functor.map_id, act₂_id, act₂_id, CategoryTheory.Functor.map_id] at h

theorem arr_app_congr {a' b' : D.cat (r.obj q)} {f : a ⟶ b} {f' : a' ⟶ b'} (h : arr f = arr f') :
    arr (m.app q f) = arr (m.app q f') := by
  obtain ⟨rfl, rfl, h, -⟩ := cell_eq_iff.1 h
  rw [eq_of_heq h]

end Mor

namespace Section

variable {D : TwoDiagram.{w, u} k P} (x : D.Section)

theorem arr_map_congr {p q : P} {u v : p ⟶ q} (h : u = v) : arr (x.map u) = arr (x.map v) := by
  subst h; rfl

theorem cell_comp_congr {p q r : P} {u u' : p ⟶ q} {v v' : q ⟶ r} (h : u = u') (h' : v = v') :
    GrayCategories.cell (x.comp u v).hom = GrayCategories.cell (x.comp u' v').hom := by
  subst h h'; rfl

theorem Hom.cell_naturality_congr {x y : D.Section} (f : x.Hom y) {p q : P} {u v : p ⟶ q}
    (h : u = v) : GrayCategories.cell (f.naturality u).hom =
      GrayCategories.cell (f.naturality v).hom := by
  subst h; rfl

end Section

end TwoDiagram

end CoherentSections

end FurtherProofs
