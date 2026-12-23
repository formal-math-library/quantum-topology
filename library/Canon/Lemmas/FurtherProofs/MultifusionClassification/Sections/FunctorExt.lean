import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Cone

/-!
# Equality of strict functors to coherent sections
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (GrayBox arr)

variable {k : Type w} [Field k] {ι : Type} {P Q R : Type u} [SmallCategory P] [SmallCategory Q]
  [SmallCategory R] [Finite (ConnectedComponents P)] [Finite (ConnectedComponents Q)]
  [Finite (ConnectedComponents R)]

/-- Strict 2-functors to coherent sections with the same comparisons, squares and components have
the same values. -/
theorem cell_map_sections {B : LinearTwoCat.{w, u} k} {D : TwoDiagram.{w, u} k P}
    {F F' : B → D.sections} (Φ : LinearTwoFun B D.sections F) (Ψ : LinearTwoFun B D.sections F')
    (h₁ : ∀ (a : B) {p q : P} (u : p ⟶ q),
      arr (Section.map (F a) u) = arr (Section.map (F' a) u))
    (h₂ : ∀ (a : B) {p q r : P} (u : p ⟶ q) (v : q ⟶ r),
      cell (Section.comp (F a) u v).hom = cell (Section.comp (F' a) u v).hom)
    (h₃ : ∀ {a b : B} (f : a ⟶ b) {p q : P} (u : p ⟶ q),
      cell (Section.Hom.naturality ((Φ.map a b).obj f) u).hom =
        cell (Section.Hom.naturality ((Ψ.map a b).obj f) u).hom)
    (h₄ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) (p : P),
      GrayCategories.cell (Section.Hom₂.app ((Φ.map a b).map η) p) =
        GrayCategories.cell (Section.Hom₂.app ((Ψ.map a b).map η) p)) {a b : B} {f g : a ⟶ b}
    (η : f ⟶ g) : GrayCategories.cell ((Φ.map a b).map η) =
      GrayCategories.cell ((Ψ.map a b).map η) := by
  have h (a : B) : F a = F' a := Section.ext_arr (h₁ a) (h₂ a)
  have h' {a b : B} (f : a ⟶ b) : arr ((Φ.map a b).obj f) = arr ((Ψ.map a b).obj f) := by
    refine Section.arr_ext (h a) (h b) (fun p => ?_) (h₃ f)
    have e := h₄ (𝟙 f) p
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at e
    exact e
  exact Section.cell_ext (h' f) (h' g) fun p => cell_of_cell (h₄ η p)

namespace TwoDiagram

variable {D : TwoDiagram.{w, u} k P} {E : TwoDiagram.{w, u} k Q} {F : TwoDiagram.{w, u} k R}

/-- Composites of strict transformations act one after the other on coherent sections. -/
theorem cell_pushFun_comp {r : Q ⥤ P} {s : R ⥤ Q} (m : Mor r D E) (n : Mor s E F)
    (l : Mor (s ⋙ r) D F) (h : ∀ (q : R) {a b : D.cat (r.obj (s.obj q))} {f g : a ⟶ b} (η : f ⟶ g),
      GrayCategories.cell (((l.fn q).map a b).map η) =
        GrayCategories.cell (((n.fn q).map _ _).map (((m.fn (s.obj q)).map a b).map η)))
    {x y : D.Section} {f g : x ⟶ y} (η : f ⟶ g) :
    GrayCategories.cell (l.pushHom₂ η) = GrayCategories.cell (n.pushHom₂ (m.pushHom₂ η)) := by
  have h' (q : R) {a b : D.cat (r.obj (s.obj q))} (f : a ⟶ b) :
      arr (l.app q f) = arr (n.app q (m.app (s.obj q) f)) := by
    have e := h q (𝟙 f)
    rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id] at e
  refine cell_map_sections l.pushFun (m.pushFun.comp n.pushFun) (fun x {p q} u => ?_)
    (fun x {p q t} u v => ?_) (fun {x y} f {p q} u => ?_) (fun {x y f g} η p => h p _) η
  · exact (l.arr_pushMap x u).trans ((h' q _).trans ((n.arr_pushMap (m.push x) u).trans
      (n.arr_app_congr (m.arr_pushMap x (s.map u)))).symm)
  · exact (l.cell_pushComp x u v).trans ((cell_of_cell (h t _)).trans
      ((n.cell_pushComp (m.push x) u v).trans
        (congrArg (mapFun (n.fn t)) (m.cell_pushComp x (s.map u) (s.map v)))).symm)
  · exact (l.cell_pushSquare f u).trans ((cell_of_cell (h q _)).trans
      ((n.cell_pushSquare (m.pushHom f) u).trans
        (congrArg (mapFun (n.fn q)) (m.cell_pushSquare f (s.map u)))).symm)

/-- The identity acts trivially on coherent sections. -/
theorem cell_pushFun_id (m : Mor (𝟭 P) D D) (h : ∀ (p : P) {a b : D.cat p} {f g : a ⟶ b}
    (η : f ⟶ g), GrayCategories.cell (((m.fn p).map a b).map η) = GrayCategories.cell η)
    {x y : D.Section} {f g : x ⟶ y} (η : f ⟶ g) :
    GrayCategories.cell (m.pushHom₂ η) = GrayCategories.cell η := by
  have h' (p : P) {a b : D.cat p} (f : a ⟶ b) : arr (m.app p f) = arr f := by
    have e := h p (𝟙 f)
    rwa [CategoryTheory.Functor.map_id] at e
  exact cell_map_sections m.pushFun (LinearTwoFun.id D.sections)
    (fun x {p q} u => (m.arr_pushMap x u).trans (h' q _))
    (fun x {p q t} u v => (m.cell_pushComp x u v).trans (cell_of_cell (h t _)))
    (fun {x y} f {p q} u => (m.cell_pushSquare f u).trans (cell_of_cell (h q _)))
    (fun {x y f g} η p => h p _) η

/-- Strict transformations act on constant coherent sections. -/
theorem cell_constFun_push {B : LinearTwoCat.{w, u} k} (c : Cone B D) {r : Q ⥤ P} (m : Mor r D E)
    (c' : Cone B E) (h : ∀ (q : Q) {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
      GrayCategories.cell (((c'.fn q).map a b).map η) =
        GrayCategories.cell (((m.fn q).map _ _).map (((c.fn (r.obj q)).map a b).map η)))
    {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    GrayCategories.cell (c'.constHom₂ η) = GrayCategories.cell (m.pushHom₂ (c.constHom₂ η)) := by
  refine cell_map_sections c'.constFun (c.constFun.comp m.pushFun) (fun a {p q} u => ?_)
    (fun a {p q t} u v => ?_) (fun {a b} f {p q} u => ?_) (fun {a b f g} η q => h q η) η
  · refine (arr_eqToHom (c'.onObj_natural u a)).trans (((m.arr_pushMap (c.const a) u).trans
      ((m.arr_app_congr (arr_eqToHom (c.onObj_natural (r.map u) a))).trans
        (congrArg arr ((m.fn q).map_id _)))).trans ?_).symm
    exact congrArg (fun b => arr (𝟙 b)) (GrayCategories.cell_eq_iff.1 (h q (𝟙 (𝟙 a)))).1.symm
  · exact (c'.cell_const_comp a u v).trans ((m.cell_pushComp (c.const a) u v).trans
      ((congrArg _ (c.cell_const_comp a _ _)).trans (map_one _))).symm
  · exact (c'.cell_constHom f u).trans ((m.cell_pushSquare (c.constHom f) u).trans
      ((congrArg _ (c.cell_constHom f _)).trans (map_one _))).symm

/-- Constant coherent sections are natural. -/
theorem cell_constFun_comp {A B : LinearTwoCat.{w, u} k} {G : A → B} (Φ : LinearTwoFun A B G)
    (c : Cone B D) (c' : Cone A D) (h : ∀ (p : P) {a b : A} {f g : a ⟶ b} (η : f ⟶ g),
      GrayCategories.cell (((c'.fn p).map a b).map η) =
        GrayCategories.cell (((c.fn p).map _ _).map ((Φ.map a b).map η)))
    {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    GrayCategories.cell (c'.constHom₂ η) =
      GrayCategories.cell (c.constHom₂ ((Φ.map a b).map η)) := by
  refine cell_map_sections c'.constFun (Φ.comp c.constFun) (fun a {p q} u => ?_)
    (fun a {p q t} u v => ?_) (fun {a b} f {p q} u => ?_) (fun {a b f g} η q => h q η) η
  · refine (arr_eqToHom (c'.onObj_natural u a)).trans
      (Eq.trans ?_ (arr_eqToHom (c.onObj_natural u (G a))).symm)
    exact congrArg (fun b => arr (𝟙 b)) (GrayCategories.cell_eq_iff.1 (h q (𝟙 (𝟙 a)))).1
  · exact (c'.cell_const_comp a u v).trans (c.cell_const_comp (G a) u v).symm
  · exact (c'.cell_constHom f u).trans (c.cell_constHom ((Φ.map a b).obj f) u).symm

end TwoDiagram

end FurtherProofs.CoherentSections
