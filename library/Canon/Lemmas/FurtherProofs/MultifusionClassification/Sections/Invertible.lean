import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Coherence

/-!
# Equivalences of coherent sections

A 1-morphism of coherent sections is an equivalence if its components are
(`TwoDiagram.Section.isEquivalence_of_app`).
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}

namespace TwoDiagram

variable {x y z : D.Section}

theorem PreHom.isCell_left (g : PreHom x y) {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    IsCell (arr (D.act v (D.act u (g.app p)) ≫ D.act v (y.map u) ≫ y.map v))
      (arr ((eqToHom (D.onObj_comp u v _).symm ≫ x.map (u ≫ v)) ≫ g.app r))
      (left (D.act v (D.act u (g.app p))) (cell (y.comp u v).hom) *
        cell (g.naturality (u ≫ v)).hom) :=
  ((isCell_cell (y.comp u v).hom).left _).trans
    (by rw [arr_comp, arr_eqToHom_comp, arr_comp, arr_act_act])
    ((isCell_cell (g.naturality (u ≫ v)).hom).congr rfl
      (by rw [arr_comp, arr_comp, arr_eqToHom_comp]))

theorem PreHom.isCell_right (g : PreHom x y) {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    IsCell (arr (D.act v (D.act u (g.app p)) ≫ D.act v (y.map u) ≫ y.map v))
      (arr ((eqToHom (D.onObj_comp u v _).symm ≫ x.map (u ≫ v)) ≫ g.app r))
      (right (y.map v) (cell (D.act₂ v (g.naturality u).hom)) *
        left (D.act v (x.map u)) (cell (g.naturality v).hom) *
          right (g.app r) (cell (x.comp u v).hom)) :=
  ((((isCell_cell (D.act₂ v (g.naturality u).hom)).right (y.map v)).congr
    (by rw [act_comp, Bicategory.Strict.assoc]) rfl).trans
      (by rw [act_comp, Bicategory.Strict.assoc])
      ((isCell_cell (g.naturality v).hom).left (D.act v (x.map u)))).trans
        (by rw [Bicategory.Strict.assoc]) ((isCell_cell (x.comp u v).hom).right (g.app r))

/-- Squares are coherent if their composites with an equivalence are. -/
theorem PreHom.isCoherent_of_comp (g : PreHom x y) (f : y ⟶ z)
    (hf : ∀ p, Bicategory.IsEquivalence (f.app p)) (h : (g.comp f).IsCoherent) :
    g.IsCoherent := fun _ _ r u v =>
  (g.isCell_left u v).eq_of_right (g.isCell_right u v) (hf r) (g.right_coherence f h u v)

namespace Section

/-- A 1-morphism of coherent sections whose components are equivalences has a left inverse. -/
theorem exists_comp_iso_id (f : x ⟶ y) (hf : ∀ p, Bicategory.IsEquivalence (f.app p)) :
    ∃ g : y ⟶ x, (∀ p, Bicategory.IsEquivalence (g.app p)) ∧ Nonempty (g ≫ f ≅ 𝟙 y) := by
  have hg (p : P) : ∃ g : y.obj p ⟶ x.obj p, Bicategory.IsEquivalence g ∧
      Nonempty (g ≫ f.app p ≅ 𝟙 (y.obj p)) := by
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf p
    exact ⟨g, ⟨f.app p, ⟨ε.symm⟩, ⟨η.symm⟩⟩, ⟨ε⟩⟩
  choose g hg i using hg
  replace i p := (i p).some
  let K {p q : P} (u : p ⟶ q) : (D.act u (g p) ≫ x.map u) ≫ f.app q ≅
      (y.map u ≫ g q) ≫ f.app q :=
    α_ _ _ _ ≪≫ whiskerLeftIso (D.act u (g p)) (f.naturality u).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (eqToIso (D.act_comp u _ _).symm ≪≫ D.act₂Iso u (i p)) (y.map u) ≪≫
        eqToIso (by rw [act_id, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]) ≪≫
          whiskerLeftIso (y.map u) (i q).symm ≪≫ (α_ _ _ _).symm
  have hK {p q : P} (u : p ⟶ q) : cell (K u).hom =
      left (D.act u (g p)) (cell (f.naturality u).inv) *
        (right (y.map u) (cell (D.act₂ u (i p).hom)) * left (y.map u) (cell (i q).inv)) := by
    simp only [K, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, eqToIso.hom,
      Iso.symm_hom, cell_comp, cell_associator_hom, cell_associator_inv, comp_whiskerRight,
      eqToHom_whiskerRight, cell_eqToHom, one_mul, mul_one, left_cell, right_cell]
    rfl
  let n {p q : P} (u : p ⟶ q) : D.act u (g p) ≫ x.map u ≅ y.map u ≫ g q :=
    have := isEquivalence_postcomp (hf q) (D.onObj u (y.obj p))
    (postcomp _ (f.app q)).preimageIso (K u)
  have hn {p q : P} (u : p ⟶ q) : right (f.app q) (cell (n u).hom) = cell (K u).hom := by
    have := isEquivalence_postcomp (hf q) (D.onObj u (y.obj p))
    rw [right_cell]
    exact congrArg cell ((postcomp _ (f.app q)).map_preimage (K u).hom)
  let G : PreHom y x := { app := g, naturality := fun {_ _} u => n u }
  have hG {p q : P} (u : p ⟶ q) : right (y.map u) (cell (D.act₂ u (i p).hom)) =
      cell ((G.comp f).naturality u).hom * left (y.map u) (cell (i q).hom) := by
    rw [PreHom.cell_comp, hn, hK, mul_assoc, mul_assoc, mul_assoc, ← map_mul, cell_inv_hom,
      map_one, mul_one, ← mul_assoc, ← map_mul, cell_hom_inv, map_one, one_mul]
  have hGf : (G.comp f).IsCoherent := (G.comp f).isCoherent_of_iso (𝟙 y) i fun {p q} u => by
    exact (congrArg₂ (fun a b => a * b) rfl (Hom.cell_id y u)).trans ((mul_one _).trans (hG u))
  refine ⟨G.toHom (G.isCoherent_of_comp f hf hGf), hg, ⟨isoOfCells i fun {p q} u => ?_⟩⟩
  exact (congrArg₂ (fun a b => a * b) rfl (Hom.cell_id y u)).trans ((mul_one _).trans ((hG u).trans
    (congrArg₂ (fun a b => a * b) ((PreHom.cell_comp _ _ _).trans
      (Hom.cell_comp₁ (G.toHom (G.isCoherent_of_comp f hf hGf)) f u).symm) rfl)))

/-- A 1-morphism of coherent sections is an equivalence if its components are. -/
theorem isEquivalence_of_app (f : x ⟶ y) (hf : ∀ p, Bicategory.IsEquivalence (f.app p)) :
    Bicategory.IsEquivalence f := by
  obtain ⟨g, hg, ⟨i⟩⟩ := exists_comp_iso_id f hf
  obtain ⟨h, -, ⟨j⟩⟩ := exists_comp_iso_id g hg
  have e : h ≅ f := (ρ_ h).symm ≪≫ whiskerLeftIso h i.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso j f ≪≫ λ_ f
  exact ⟨g, ⟨j.symm ≪≫ whiskerRightIso e g⟩, ⟨i⟩⟩

end Section

end TwoDiagram

end FurtherProofs.CoherentSections
