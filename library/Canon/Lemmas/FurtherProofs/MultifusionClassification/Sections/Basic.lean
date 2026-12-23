import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Diagram

/-!
# Coherent sections of a diagram of 2-categories

A coherent section of a diagram of 2-categories is an object of each of the 2-categories with
equivalences along the morphisms of the index category, which compose up to coherent isomorphisms.
The coherent sections are the objects of the homotopy limit of the diagram, a strict 2-category.

## Main definitions

* `TwoDiagram.Section`: coherent sections;
* `TwoDiagram.Section.Hom`, `TwoDiagram.Section.Hom₂`: their 1- and 2-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P]

namespace TwoDiagram

variable (D : TwoDiagram k P)

/-- A coherent section. -/
structure Section where
  /-- The objects. -/
  obj (p : P) : D.cat p
  /-- The comparisons along the morphisms. -/
  map {p q : P} (u : p ⟶ q) : D.onObj u (obj p) ⟶ obj q
  /-- The comparisons are equivalences. -/
  isEquivalence {p q : P} (u : p ⟶ q) : Bicategory.IsEquivalence (map u)
  /-- The comparisons compose. -/
  comp {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    D.act v (map u) ≫ map v ≅ eqToHom (D.onObj_comp u v (obj p)).symm ≫ map (u ≫ v)
  /-- The composition is associative. -/
  assoc {p q r s : P} (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s) :
    right (map w) (cell (D.act₂ w (comp u v).hom)) * cell (comp (u ≫ v) w).hom =
      left (D.act w (D.act v (map u))) (cell (comp v w).hom) * cell (comp u (v ≫ w)).hom

namespace Section

variable {D}

/-- A 1-morphism of coherent sections. -/
structure Hom (x y : D.Section) where
  /-- The 1-morphisms. -/
  app (p : P) : x.obj p ⟶ y.obj p
  /-- They commute with the comparisons. -/
  naturality {p q : P} (u : p ⟶ q) : D.act u (app p) ≫ y.map u ≅ x.map u ≫ app q
  /-- The squares compose. -/
  comp {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    left (D.act v (D.act u (app p))) (cell (y.comp u v).hom) * cell (naturality (u ≫ v)).hom =
      right (y.map v) (cell (D.act₂ v (naturality u).hom)) *
        left (D.act v (x.map u)) (cell (naturality v).hom) *
          right (app r) (cell (x.comp u v).hom)

/-- A 2-morphism of coherent sections. -/
@[ext]
structure Hom₂ {x y : D.Section} (f g : Hom x y) where
  /-- The 2-morphisms. -/
  app (p : P) : f.app p ⟶ g.app p
  /-- They are compatible with the squares. -/
  naturality {p q : P} (u : p ⟶ q) :
    D.act₂ u (app p) ▷ y.map u ≫ (g.naturality u).hom =
      (f.naturality u).hom ≫ x.map u ◁ app q

section

variable {x y z : D.Section}

theorem Hom₂.cell_naturality {f g : Hom x y} (η : Hom₂ f g) {p q : P} (u : p ⟶ q) :
    right (y.map u) (cell (D.act₂ u (η.app p))) * cell (g.naturality u).hom =
      cell (f.naturality u).hom * left (x.map u) (cell (η.app q)) := by
  rw [left_cell, right_cell, ← cell_comp, ← cell_comp, η.naturality]

/-- A 2-morphism of coherent sections from an equation of cells. -/
def Hom₂.ofCells {f g : Hom x y} (app : ∀ p, f.app p ⟶ g.app p)
    (h : ∀ {p q : P} (u : p ⟶ q),
      right (y.map u) (cell (D.act₂ u (app p))) * cell (g.naturality u).hom =
        cell (f.naturality u).hom * left (x.map u) (cell (app q))) : Hom₂ f g where
  app := app
  naturality u := cell_injective (by
    rw [cell_comp, cell_comp, ← left_cell, ← right_cell, h])

instance (x y : D.Section) : Category (Hom x y) where
  Hom f g := Hom₂ f g
  id f :=
    { app := fun p => 𝟙 (f.app p)
      naturality := fun u => by rw [act₂_id, id_whiskerRight, Category.id_comp, whiskerLeft_id,
        Category.comp_id] }
  comp η θ :=
    { app := fun p => η.app p ≫ θ.app p
      naturality := fun u => by
        rw [act₂_comp, comp_whiskerRight, Category.assoc, θ.naturality, ← Category.assoc,
          η.naturality, Category.assoc, whiskerLeft_comp] }
  id_comp η := Hom₂.ext (funext fun p => Category.id_comp _)
  comp_id η := Hom₂.ext (funext fun p => Category.comp_id _)
  assoc η θ κ := Hom₂.ext (funext fun p => Category.assoc _ _ _)

/-- Isomorphisms of 1-morphisms of coherent sections are made of isomorphisms. -/
def isoOfCells {f g : Hom x y} (app : ∀ p, f.app p ≅ g.app p)
    (h : ∀ {p q : P} (u : p ⟶ q),
      right (y.map u) (cell (D.act₂ u (app p).hom)) * cell (g.naturality u).hom =
        cell (f.naturality u).hom * left (x.map u) (cell (app q).hom)) : f ≅ g where
  hom := Hom₂.ofCells (fun p => (app p).hom) h
  inv := Hom₂.ofCells (fun p => (app p).inv) fun {p q} u => mul_swap (h u)
    (by rw [← map_mul, ← cell_comp, ← act₂_comp, Iso.inv_hom_id, act₂_id, cell_id, map_one])
    (by rw [← map_mul, ← cell_comp, Iso.hom_inv_id, cell_id, map_one])
  hom_inv_id := Hom₂.ext (funext fun p => (app p).hom_inv_id)
  inv_hom_id := Hom₂.ext (funext fun p => (app p).inv_hom_id)

/-- Isomorphisms with trivial cells between 1-morphisms with the same squares. -/
def isoOfOne {f g : Hom x y} (app : ∀ p, f.app p ≅ g.app p) (h₁ : ∀ p, cell (app p).hom = 1)
    (h₂ : ∀ {p q : P} (u : p ⟶ q), cell (D.act₂ u (app p).hom) = 1)
    (h : ∀ {p q : P} (u : p ⟶ q), cell (f.naturality u).hom = cell (g.naturality u).hom) : f ≅ g :=
  isoOfCells app fun u => by rw [h₁, h₂, map_one, map_one, one_mul, mul_one, h]

/-- The identity of a coherent section. -/
def Hom.id (x : D.Section) : Hom x x where
  app p := 𝟙 (x.obj p)
  naturality {p q} u := eqToIso (by
    rw [act_id, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id])
  comp u v := by
    simp only [eqToIso.hom, cell_eqToHom, cell_act₂_eqToHom, map_one, one_mul, mul_one, act_id,
      left_id_cell, right_id_cell]

/-- The composite of two 1-morphisms of coherent sections. -/
def Hom.comp₁ (f : Hom x y) (g : Hom y z) : Hom x z where
  app p := f.app p ≫ g.app p
  naturality {p q} u :=
    whiskerRightIso (eqToIso (D.act_comp u _ _)) (z.map u) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (D.act u (f.app p)) (g.naturality u) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (f.naturality u) (g.app q) ≪≫ α_ _ _ _
  comp {p q r} u v := by
    have hf := f.comp u v
    have hg := g.comp u v
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, eqToIso.hom, Iso.symm_hom,
      act₂_comp, cell_comp, cell_associator_hom, cell_associator_inv, cell_act₂_associator_hom,
      cell_act₂_associator_inv, cell_act₂_whiskerLeft, cell_act₂_whiskerRight,
      eqToHom_whiskerRight, cell_eqToHom, cell_act₂_eqToHom, one_mul, mul_one,
      ← left_cell, ← right_cell, act_comp, left_comp_apply, right_comp_apply]
    have e := exchange (D.act₂ v (f.naturality u).hom) (g.naturality v).hom
    simp only [act_comp, left_comp_apply, right_comp_apply] at e
    rw [left_act, ← mul_assoc, ← map_mul, hg, map_mul, map_mul, mul_assoc,
      left_right_apply _ (g.app r), ← map_mul (right (g.app r)), hf]
    simp only [map_mul, mul_assoc, left_right_apply] at e ⊢
    rw [mul_mul_eq e]

theorem Hom.app_comp₁ (f : Hom x y) (g : Hom y z) (p : P) :
    (f.comp₁ g).app p = f.app p ≫ g.app p := rfl

theorem Hom.app_id (x : D.Section) (p : P) : (Hom.id x).app p = 𝟙 (x.obj p) := rfl

theorem Hom.cell_comp₁ (f : Hom x y) (g : Hom y z) {p q : P} (u : p ⟶ q) :
    cell ((f.comp₁ g).naturality u).hom = left (D.act u (f.app p)) (cell (g.naturality u).hom) *
      right (g.app q) (cell (f.naturality u).hom) := by
  simp only [comp₁, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, eqToIso.hom,
    Iso.symm_hom, cell_comp, cell_associator_hom, cell_associator_inv, eqToHom_whiskerRight,
    cell_eqToHom, one_mul, mul_one, left_cell, right_cell]

theorem Hom.cell_id (x : D.Section) {p q : P} (u : p ⟶ q) :
    cell ((Hom.id x).naturality u).hom = 1 := by
  rw [Hom.id, eqToIso.hom, cell_eqToHom]

theorem Hom.cell_id_comp₁ (f : Hom x y) {p q : P} (u : p ⟶ q) :
    cell (((Hom.id x).comp₁ f).naturality u).hom = cell (f.naturality u).hom := by
  rw [Hom.cell_comp₁, Hom.cell_id, map_one, mul_one, Hom.app_id, act_id, left_id_cell]

theorem Hom.cell_comp₁_id (f : Hom x y) {p q : P} (u : p ⟶ q) :
    cell ((f.comp₁ (Hom.id y)).naturality u).hom = cell (f.naturality u).hom := by
  rw [Hom.cell_comp₁, Hom.cell_id, map_one, one_mul, Hom.app_id, right_id_cell]

theorem Hom.cell_comp₁_comp₁ {t : D.Section} (f : Hom x y) (g : Hom y z) (h : Hom z t) {p q : P}
    (u : p ⟶ q) : cell (((f.comp₁ g).comp₁ h).naturality u).hom =
      cell ((f.comp₁ (g.comp₁ h)).naturality u).hom := by
  rw [Hom.cell_comp₁, Hom.cell_comp₁, Hom.cell_comp₁, Hom.cell_comp₁, Hom.app_comp₁,
    Hom.app_comp₁, act_comp]
  simp only [left_comp_apply, right_comp_apply, map_mul, mul_assoc, left_right_apply]

theorem whiskerLeft_aux (f : Hom x y) {g h : Hom y z} (η : Hom₂ g h) {p q : P} (u : p ⟶ q) :
    right (z.map u) (cell (D.act₂ u (f.app p ◁ η.app p))) *
        cell ((f.comp₁ h).naturality u).hom =
      cell ((f.comp₁ g).naturality u).hom * left (x.map u) (cell (f.app q ◁ η.app q)) := by
  have e := exchange (f.naturality u).hom (η.app q)
  rw [left_comp_apply, left_comp_apply] at e
  rw [Hom.cell_comp₁, Hom.cell_comp₁, cell_act₂_whiskerLeft, ← left_right_apply, ← mul_assoc,
    ← map_mul, η.cell_naturality, map_mul, mul_assoc, mul_assoc, e, left_cell (f.app q)]

theorem whiskerRight_aux {f g : Hom x y} (η : Hom₂ f g) (h : Hom y z) {p q : P} (u : p ⟶ q) :
    right (z.map u) (cell (D.act₂ u (η.app p ▷ h.app p))) *
        cell ((g.comp₁ h).naturality u).hom =
      cell ((f.comp₁ h).naturality u).hom * left (x.map u) (cell (η.app q ▷ h.app q)) := by
  have e := exchange (D.act₂ u (η.app p)) (h.naturality u).hom
  rw [right_comp_apply, right_comp_apply] at e
  rw [Hom.cell_comp₁, Hom.cell_comp₁, cell_act₂_whiskerRight, mul_mul_eq e.symm, ← map_mul,
    η.cell_naturality, map_mul, mul_assoc, ← left_right_apply _ (h.app q),
    right_cell (h.app q) (η.app q)]

instance : Bicategory D.Section where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp₁
  homCategory x y := inferInstanceAs (Category (Hom x y))
  whiskerLeft f _ _ η := Hom₂.ofCells (fun p => f.app p ◁ η.app p) fun u => whiskerLeft_aux f η u
  whiskerRight η h := Hom₂.ofCells (fun p => η.app p ▷ h.app p) fun u => whiskerRight_aux η h u
  associator f g h := isoOfOne (fun p => α_ (f.app p) (g.app p) (h.app p))
    (fun _ => cell_associator_hom _ _ _) (fun u => cell_act₂_associator_hom D u _ _ _)
    fun u => Hom.cell_comp₁_comp₁ f g h u
  leftUnitor f := isoOfOne (fun p => λ_ (f.app p)) (fun _ => cell_leftUnitor_hom _)
    (fun u => cell_act₂_leftUnitor_hom D u _) fun u => Hom.cell_id_comp₁ f u
  rightUnitor f := isoOfOne (fun p => ρ_ (f.app p)) (fun _ => cell_rightUnitor_hom _)
    (fun u => cell_act₂_rightUnitor_hom D u _) fun u => Hom.cell_comp₁_id f u
  whiskerLeft_id _ _ := Hom₂.ext (funext fun _ => Bicategory.whiskerLeft_id _ _)
  whiskerLeft_comp _ _ _ _ _ _ := Hom₂.ext (funext fun _ => Bicategory.whiskerLeft_comp _ _ _)
  id_whiskerLeft _ := Hom₂.ext (funext fun _ => Bicategory.id_whiskerLeft _)
  comp_whiskerLeft _ _ _ _ _ := Hom₂.ext (funext fun _ => Bicategory.comp_whiskerLeft _ _ _)
  id_whiskerRight _ _ := Hom₂.ext (funext fun _ => Bicategory.id_whiskerRight _ _)
  comp_whiskerRight _ _ _ := Hom₂.ext (funext fun _ => Bicategory.comp_whiskerRight _ _ _)
  whiskerRight_id _ := Hom₂.ext (funext fun _ => Bicategory.whiskerRight_id _)
  whiskerRight_comp _ _ _ := Hom₂.ext (funext fun _ => Bicategory.whiskerRight_comp _ _ _)
  whisker_assoc _ _ _ _ _ := Hom₂.ext (funext fun _ => Bicategory.whisker_assoc _ _ _)
  whisker_exchange _ _ := Hom₂.ext (funext fun _ => Bicategory.whisker_exchange _ _)
  pentagon _ _ _ _ := Hom₂.ext (funext fun _ => Bicategory.pentagon _ _ _ _)
  triangle _ _ := Hom₂.ext (funext fun _ => Bicategory.triangle _ _)

end

section

variable {x y z : D.Section}

theorem hom_ext {f g : x ⟶ y} (h : ∀ p, f.app p = g.app p)
    (h' : ∀ {p q : P} (u : p ⟶ q), cell (f.naturality u).hom = cell (g.naturality u).hom) :
    f = g := by
  obtain ⟨f, f', hf⟩ := f
  obtain ⟨g, g', hg⟩ := g
  obtain rfl : f = g := funext h
  obtain rfl : @f' = @g' := by
    funext p q u
    exact Iso.ext (cell_injective (h' u))
  rfl

theorem hom₂_ext {f g : x ⟶ y} {η θ : f ⟶ g} (h : ∀ p, η.app p = θ.app p) : η = θ :=
  Hom₂.ext (funext h)

theorem cell_eqToHom_app {f g : x ⟶ y} (h : f = g) (p : P) : cell ((eqToHom h).app p) = 1 := by
  subst h; exact cell_id _

theorem cell_app_eqToHom {f f' g g' : x ⟶ y} (h : f = f') (θ : f' ⟶ g) (h' : g = g') (p : P) :
    cell ((eqToHom h ≫ θ ≫ eqToHom h').app p) = cell (θ.app p) := by
  subst h h'; rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

theorem iso_eq_eqToIso {f g : x ⟶ y} (e : f ≅ g) (h : f = g) (he : ∀ p, cell (e.hom.app p) = 1) :
    e = eqToIso h :=
  Iso.ext (hom₂_ext fun p => cell_injective (by rw [he, eqToIso.hom, cell_eqToHom_app]))

instance : Bicategory.Strict D.Section where
  id_comp f := hom_ext (fun _ => Bicategory.Strict.id_comp _) fun u => Hom.cell_id_comp₁ f u
  comp_id f := hom_ext (fun _ => Bicategory.Strict.comp_id _) fun u => Hom.cell_comp₁_id f u
  assoc f g h := hom_ext (fun _ => Bicategory.Strict.assoc _ _ _)
    fun u => Hom.cell_comp₁_comp₁ f g h u
  leftUnitor_eqToIso _ := iso_eq_eqToIso _ _ fun _ => cell_leftUnitor_hom _
  rightUnitor_eqToIso _ := iso_eq_eqToIso _ _ fun _ => cell_rightUnitor_hom _
  associator_eqToIso _ _ _ := iso_eq_eqToIso _ _ fun _ => cell_associator_hom _ _ _

end

section Linear

variable {x y : D.Section} (f g : x ⟶ y)

/-- The 2-morphisms of coherent sections as a subspace of the families of 2-morphisms. -/
def subspace : Submodule k (∀ p, f.app p ⟶ g.app p) where
  carrier := {η | ∀ {p q : P} (u : p ⟶ q), D.act₂ u (η p) ▷ y.map u ≫ (g.naturality u).hom =
    (f.naturality u).hom ≫ x.map u ◁ η q}
  zero_mem' {p q} u := by
    rw [Pi.zero_apply, Pi.zero_apply, act₂_zero, zero_whiskerRight, Limits.zero_comp,
      whiskerLeft_zero, Limits.comp_zero]
  add_mem' {η θ} hη hθ p q u := by
    rw [Pi.add_apply, Pi.add_apply, act₂_add, LocallyLinear.add_whiskerRight (k := k),
      Preadditive.add_comp, hη, hθ, LocallyLinear.whiskerLeft_add (k := k), Preadditive.comp_add]
  smul_mem' c η hη p q u := by
    rw [Pi.smul_apply, Pi.smul_apply, act₂_smul, LocallyLinear.smul_whiskerRight (k := k),
      Linear.smul_comp, hη, LocallyLinear.whiskerLeft_smul (k := k), Linear.comp_smul]

/-- The 2-morphisms of coherent sections are the elements of the subspace. -/
def equivSubspace : (f ⟶ g) ≃ subspace f g where
  toFun η := ⟨η.app, η.naturality⟩
  invFun η := ⟨η.1, η.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (x y : D.Section) : Preadditive (x ⟶ y) where
  homGroup f g := (equivSubspace f g).addCommGroup
  add_comp _ _ _ _ _ _ := hom₂_ext fun _ => Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := hom₂_ext fun _ => Preadditive.comp_add _ _ _ _ _ _

instance (x y : D.Section) : Linear k (x ⟶ y) where
  homModule f g := (equivSubspace f g).module k
  smul_comp _ _ _ _ _ _ := hom₂_ext fun _ => Linear.smul_comp _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := hom₂_ext fun _ => Linear.comp_smul _ _ _ _ _ _

end Linear

end Section

end TwoDiagram

end FurtherProofs.CoherentSections
