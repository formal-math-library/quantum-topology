import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Restrict
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Transport
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Products
import Mathlib.CategoryTheory.Elements

/-!
# Coherence of comparisons along jointly faithful 1-morphisms

Comparisons of objects, of 1-morphisms and of 2-morphisms are coherent if jointly faithful
1-morphisms to coherent sections commute with them.

## Main definitions

* `TwoDiagram.Section.elements`: the restriction of a coherent section to a covering.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr_comp)

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] (D : TwoDiagram.{w, u} k P)

namespace TwoDiagram

/-- The composite with a square of a square whose composite with it is given. -/
theorem exists_square {p q : P} {u : p ⟶ q} {a b c : D.cat p} {a' b' c' : D.cat q}
    {m : D.onObj u a ⟶ a'} {l : D.onObj u b ⟶ b'} {n : D.onObj u c ⟶ c'} {h : a ⟶ b}
    {h' : a' ⟶ b'} {f : b ⟶ c} {f' : b' ⟶ c'} {g : a ⟶ c} {g' : a' ⟶ c'}
    (s : D.act u f ≫ n ≅ l ≫ f') (t : D.act u g ≫ n ≅ m ≫ g') (j : h ≫ f ≅ g)
    (j' : h' ≫ f' ≅ g') :
    ∃ d : (D.act u h ≫ l) ≫ f' ≅ (m ≫ h') ≫ f',
      right n (cell (D.act₂ u j.hom)) * cell t.hom =
        left (D.act u h) (cell s.hom) * cell d.hom * left m (cell j'.hom) := by
  refine ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ s.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (eqToIso (D.act_comp u h f).symm ≪≫ D.act₂Iso u j) n ≪≫ t ≪≫
      whiskerLeftIso m j'.symm ≪≫ (α_ _ _ _).symm, ?_⟩
  have h₁ : left (D.act u h) (cell s.hom) * left (D.act u h) (cell s.inv) = 1 := by
    rw [← map_mul, cell_hom_inv, map_one]
  have h₂ : left m (cell j'.inv) * left m (cell j'.hom) = 1 := by
    rw [← map_mul, cell_inv_hom, map_one]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, eqToIso.hom, Iso.symm_hom,
    cell_comp, cell_associator_hom, cell_associator_inv, comp_whiskerRight, eqToHom_whiskerRight,
    cell_eqToHom, one_mul, mul_one, ← left_cell, ← right_cell]
  rw [← mul_assoc (left (D.act u h) (cell s.hom)), h₁, one_mul, mul_assoc, mul_assoc, h₂, mul_one]
  rfl

section

variable {D} (Φ : P ⥤ Type u)

/-- The restriction of a family with comparisons to a covering. -/
@[reducible]
def PreSection.elements (x : PreSection D) :
    PreSection (D.restrict (CategoryOfElements.π Φ)) where
  obj e := x.obj e.1
  map w := x.map w.1
  comp w w' := x.comp w.1 w'.1

/-- The restriction of a coherent section to a covering. -/
@[reducible]
def Section.elements (x : D.Section) : (D.restrict (CategoryOfElements.π Φ)).Section where
  obj e := x.obj e.1
  map w := x.map w.1
  isEquivalence w := x.isEquivalence w.1
  comp w w' := x.comp w.1 w'.1
  assoc w w' w'' := x.assoc w.1 w'.1 w''.1

variable {Φ} [∀ {p q : P} (u : p ⟶ q), IsIso (Φ.map u)]

theorem map_injective {p q : P} (u : p ⟶ q) : Function.Injective (Φ.map u) :=
  (asIso (Φ.map u)).toEquiv.injective

theorem map_surjective {p q : P} (u : p ⟶ q) : Function.Surjective (Φ.map u) :=
  (asIso (Φ.map u)).toEquiv.surjective

/-- Comparisons are coherent if jointly faithful 1-morphisms to a coherent section on a covering
commute with them. -/
theorem PreSection.isCoherent_of_covering {x : PreSection D}
    {L : (D.restrict (CategoryOfElements.π Φ)).Section} (f : PreSection.Hom (x.elements Φ) L)
    (hf : ∀ p, AreJointlyFaithful fun s : Φ.obj p => f.app (Φ.elementsMk p s)) :
    x.IsCoherent := by
  intro p q r s u v w
  obtain ⟨α, hα⟩ := (x.isCell_left u v w).exists_hom
  obtain ⟨β, hβ⟩ := (x.isCell_right u v w).exists_hom
  refine hα.symm.trans ((congrArg cell (hf s fun t => cell_injective ?_)).trans hβ)
  obtain ⟨t, rfl⟩ := map_surjective w t
  obtain ⟨t, rfl⟩ := map_surjective v t
  obtain ⟨t, rfl⟩ := map_surjective u t
  let e := Φ.elementsMk q (Φ.map u t)
  let e' := Φ.elementsMk r (Φ.map v (Φ.map u t))
  have h := f.right_coherence (CategoryOfElements.homMk (Φ.elementsMk p t) e u rfl)
    (CategoryOfElements.homMk e e' v rfl)
    (CategoryOfElements.homMk e' (Φ.elementsMk s (Φ.map w e'.2)) w rfl)
  exact (right_cell _ α).symm.trans ((congrArg _ hα).trans (h.trans ((congrArg _ hβ.symm).trans
    (right_cell _ β))))

end

section

variable {D} {I : Type*} {x y : D.Section} {z : I → D.Section} (π : ∀ i, y ⟶ z i)
  (hπ : ∀ p, AreJointlyFaithful fun i => (π i).app p)

include hπ

/-- Squares are coherent if their composites with jointly faithful 1-morphisms are. -/
theorem PreHom.isCoherent_of_areJointlyFaithful (g : PreHom x y)
    (h : ∀ i, (g.comp (π i)).IsCoherent) : g.IsCoherent := by
  intro p q r u v
  obtain ⟨α, hα⟩ := (g.isCell_left u v).exists_hom
  obtain ⟨β, hβ⟩ := (g.isCell_right u v).exists_hom
  refine hα.symm.trans ((congrArg cell (hπ r fun i => cell_injective ?_)).trans hβ)
  rw [← right_cell, ← right_cell, hα, hβ, g.right_coherence (π i) (h i)]

/-- Families of 2-morphisms are natural if their composites with jointly faithful 1-morphisms
are. -/
theorem Section.exists_hom₂ {f g : x ⟶ y} (η : ∀ p, f.app p ⟶ g.app p)
    (θ : ∀ i, f ≫ π i ⟶ g ≫ π i) (h : ∀ i p, (θ i).app p = η p ▷ (π i).app p) :
    ∃ η' : f ⟶ g, ∀ p, η'.app p = η p := by
  refine ⟨⟨η, fun {p q} u => hπ q fun i => cell_injective ?_⟩, fun p => rfl⟩
  have e : right ((z i).map u) (cell (D.act₂ u (η p ▷ (π i).app p))) *
      cell ((Section.Hom.comp₁ g (π i)).naturality u).hom =
        cell ((Section.Hom.comp₁ f (π i)).naturality u).hom *
          left (x.map u) (cell (η q ▷ (π i).app q)) := by
    have e := (θ i).cell_naturality u
    rw [h, h] at e
    exact e
  have e₁ := exchange (D.act₂ u (η p)) ((π i).naturality u).hom
  rw [cell_act₂_whiskerRight, Section.Hom.cell_comp₁, Section.Hom.cell_comp₁,
    ← right_comp_apply, ← mul_assoc, ← e₁, right_comp_apply, mul_assoc, mul_assoc] at e
  refine mul_left_cancel_of (c := left (D.act u (f.app p)) (cell ((π i).naturality u).hom))
    (d := left (D.act u (f.app p)) (cell ((π i).naturality u).inv))
    (by rw [← map_mul, cell_inv_hom, map_one]) ?_
  rw [← right_cell, ← right_cell, cell_comp, cell_comp, map_mul, map_mul, ← right_cell, ← left_cell,
    e, ← right_cell, left_right_apply]

/-- A family of 1-morphisms whose composites with jointly faithful 1-morphisms are 1-morphisms of
coherent sections is one. -/
theorem Section.exists_hom {h : ∀ p, x.obj p ⟶ y.obj p} {g : ∀ i, x ⟶ z i}
    (j : ∀ i p, h p ≫ (π i).app p ≅ (g i).app p)
    (κ : ∀ {p q : P} (u : p ⟶ q), D.act u (h p) ≫ y.map u ≅ x.map u ≫ h q)
    (hκ : ∀ i {p q : P} (u : p ⟶ q),
      right ((z i).map u) (cell (D.act₂ u (j i p).hom)) * cell ((g i).naturality u).hom =
        left (D.act u (h p)) (cell ((π i).naturality u).hom) *
          right ((π i).app q) (cell (κ u).hom) * left (x.map u) (cell (j i q).hom)) :
    ∃ f : x ⟶ y, f.app = h ∧ ∀ i, Nonempty (f ≫ π i ≅ g i) := by
  let G : PreHom x y := { app := h, naturality := κ }
  have hG (i : I) {p q : P} (u : p ⟶ q) :
      right ((z i).map u) (cell (D.act₂ u (j i p).hom)) * cell ((g i).naturality u).hom =
        cell ((G.comp (π i)).naturality u).hom * left (x.map u) (cell (j i q).hom) := by
    rw [PreHom.cell_comp]
    exact hκ i u
  have e := G.isCoherent_of_areJointlyFaithful π hπ fun i =>
    (G.comp (π i)).isCoherent_of_iso (g i) (j i) fun u => hG i u
  exact ⟨G.toHom e, rfl, fun i => ⟨isoOfCells (j i) fun u => (hG i u).trans
    (congrArg (fun a => a * _) ((PreHom.cell_comp _ _ _).trans
      (Hom.cell_comp₁ (G.toHom e) (π i) u).symm))⟩⟩

end

end TwoDiagram

end FurtherProofs.CoherentSections
