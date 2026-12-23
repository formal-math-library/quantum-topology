import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Invertible
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.PushFun

/-!
# Levelwise equivalences of diagrams

A strict transformation of diagrams whose 2-functors are equivalences on 1-morphisms is an
equivalence on the 1-morphisms of coherent sections (`TwoDiagram.isEquivalence_pushFunctor`).
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D E : TwoDiagram.{w, u} k P}
  (m : TwoDiagram.Mor (𝟭 P) D E)

namespace TwoDiagram

variable {x y z : D.Section}

/-- The image of a family of squares. -/
def PreHom.push (g : PreHom x y) : PreHom (m.push x) (m.push y) where
  app p := m.app p (g.app p)
  naturality {p q} u := castIso
    (by rw [arr_comp, Mor.arr_pushMap, ← Mor.arr_natural, ← arr_comp, ← Mor.app_comp]; rfl)
    (by rw [arr_comp, Mor.arr_pushMap, ← arr_comp, ← Mor.app_comp]; rfl)
    (m.appIso q (g.naturality u))

theorem PreHom.push_heq (g : PreHom x y) {p q : P} (u : p ⟶ q) :
    GrayCategories.cell ((g.push m).naturality u).hom =
      GrayCategories.cell (((m.fn q).map _ _).map (g.naturality u).hom) :=
  castIso_heq _ _ _

theorem PreHom.cell_push (g : PreHom x y) {p q : P} (u : p ⟶ q) :
    cell ((g.push m).naturality u).hom = mapFun (m.fn q) (cell (g.naturality u).hom) :=
  cell_castIso _ _ _

theorem PreHom.isCoherent_of_push (hm : ∀ p a b, ((m.fn p).map a b).Faithful) (g : PreHom x y)
    (h : (g.push m).IsCoherent) : g.IsCoherent := fun p q r u v => by
  have := hm r
  refine IsCell.eq_of_mapFun (m.fn r) (g.isCell_left u v) (g.isCell_right u v) ?_
  have e := h u v
  have h₁ : cell (E.act₂ v ((g.push m).naturality u).hom) =
      cell (((m.fn r).map _ _).map (D.act₂ v (g.naturality u).hom)) :=
    cell_of_cell ((cell_act₂_congr _ v (g.push_heq m u)).trans (m.natural v _).symm)
  have h₂ : arr (E.act v (E.act u ((g.push m).app p))) =
      arr (m.app r (D.act v (D.act u (g.app p)))) :=
    (arr_act_congr _ v (m.arr_natural u _).symm).trans (m.arr_natural v _).symm
  rw [h₁, right_arr (m.arr_pushMap y v), left_arr h₂, left_arr (m.arr_act_pushMap x u v),
    PreHom.cell_push, PreHom.cell_push, Mor.cell_pushComp, Mor.cell_pushComp] at e
  rw [map_mul, map_mul, map_mul, mapFun_left, mapFun_right, mapFun_left, mapFun_right]
  exact e

variable {m}

theorem faithful_pushFunctor (hm : ∀ p a b, ((m.fn p).map a b).Faithful) (x y : D.Section) :
    (m.pushFunctor x y).Faithful where
  map_injective {f g η θ} h := Section.hom₂_ext fun p => by
    have := hm p (x.obj p) (y.obj p)
    exact ((m.fn p).map _ _).map_injective (congrArg (fun t => Section.Hom₂.app t p) h)

theorem full_pushFunctor (hm : ∀ p a b, ((m.fn p).map a b).Faithful)
    (hm' : ∀ p a b, ((m.fn p).map a b).Full) (x y : D.Section) : (m.pushFunctor x y).Full where
  map_surjective {f g} θ := by
    have hf (p : P) : ∃ η : f.app p ⟶ g.app p, ((m.fn p).map _ _).map η = θ.app p := by
      have := hm' p (x.obj p) (y.obj p)
      exact ((m.fn p).map _ _).map_surjective (θ.app p)
    choose η hη using hf
    refine ⟨Section.Hom₂.ofCells η fun {p q} u => ?_, Section.hom₂_ext hη⟩
    have := hm q (D.onObj u (x.obj p)) (y.obj q)
    have h := θ.cell_naturality u
    have h₁ : cell (E.act₂ u (θ.app p)) = mapFun (m.fn q) (cell (D.act₂ u (η p))) := by
      rw [← hη]; exact (cell_of_cell (m.natural u _)).symm
    have e₁ : mapFun (m.fn q) (right (y.map u) (cell (D.act₂ u (η p)))) =
        right ((m.push y).map u) (cell (E.act₂ u (θ.app p))) := by
      rw [h₁, mapFun_right, right_arr (m.arr_pushMap y u)]; rfl
    have e₂ : mapFun (m.fn q) (left (x.map u) (cell (η q))) =
        left ((m.push x).map u) (cell (θ.app q)) := by
      rw [← hη, mapFun_left, left_arr (m.arr_pushMap x u)]; rfl
    refine IsCell.eq_of_mapFun (m.fn q) (((isCell_cell (D.act₂ u (η p))).right (y.map u)).mul
      (isCell_cell (g.naturality u).hom)) ((isCell_cell (f.naturality u).hom).mul
        ((isCell_cell (η q)).left (x.map u))) ?_
    rw [map_mul, map_mul, e₁, e₂]
    exact (congrArg₂ (fun a b => a * b) rfl (m.cell_pushSquare g u).symm).trans (h.trans
      (congrArg₂ (fun a b => a * b) (m.cell_pushSquare f u) rfl))

theorem essSurj_pushFunctor (hm : ∀ p a b, ((m.fn p).map a b).IsEquivalence) (x y : D.Section) :
    (m.pushFunctor x y).EssSurj where
  mem_essImage h := by
    have hf (p : P) : ∃ f : x.obj p ⟶ y.obj p, Nonempty (m.app p f ≅ h.app p) := by
      have := hm p (x.obj p) (y.obj p)
      exact CategoryTheory.Functor.EssSurj.mem_essImage (F := (m.fn p).map _ _) (h.app p)
    choose f i using hf
    replace i p := (i p).some
    let K {p q : P} (u : p ⟶ q) :
        E.act u (m.app p (f p)) ≫ m.pushMap y u ≅ m.pushMap x u ≫ m.app q (f q) :=
      whiskerRightIso (E.act₂Iso u (i p)) _ ≪≫ h.naturality u ≪≫ whiskerLeftIso _ (i q).symm
    have hK {p q : P} (u : p ⟶ q) : cell (K u).hom = right (m.pushMap y u)
        (cell (E.act₂ u (i p).hom)) * (cell (h.naturality u).hom *
          left (m.pushMap x u) (cell (i q).inv)) := by
      simp only [K, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, cell_comp,
        left_cell, right_cell]
      rfl
    let n {p q : P} (u : p ⟶ q) : D.act u (f p) ≫ y.map u ≅ x.map u ≫ f q :=
      have := hm q (D.onObj u (x.obj p)) (y.obj q)
      ((m.fn q).map _ _).preimageIso (castIso
        (by rw [arr_comp, Mor.arr_pushMap, ← Mor.arr_natural, ← arr_comp, ← Mor.app_comp]; rfl)
        (by rw [arr_comp, Mor.arr_pushMap, ← arr_comp, ← Mor.app_comp]; rfl) (K u))
    have hn {p q : P} (u : p ⟶ q) : mapFun (m.fn q) (cell (n u).hom) = cell (K u).hom := by
      have := hm q (D.onObj u (x.obj p)) (y.obj q)
      exact (congrArg cell (((m.fn q).map _ _).map_preimage _)).trans (cell_castIso _ _ _)
    let F : PreHom x y := { app := f, naturality := fun {_ _} u => n u }
    have hF {p q : P} (u : p ⟶ q) : right (m.pushMap y u) (cell (E.act₂ u (i p).hom)) *
        cell (h.naturality u).hom = cell ((F.push m).naturality u).hom *
          left (m.pushMap x u) (cell (i q).hom) := by
      rw [PreHom.cell_push, hn, hK, mul_assoc, mul_assoc, ← map_mul, cell_inv_hom, map_one, mul_one]
    have hF' : F.IsCoherent := F.isCoherent_of_push m (fun p a b => (hm p a b).faithful)
      ((F.push m).isCoherent_of_iso h i fun {_ _} u => hF u)
    exact ⟨F.toHom hF', ⟨Section.isoOfCells i fun {p q} u => (hF u).trans
      (congrArg₂ (fun a b => a * b) ((F.cell_push m u).trans
        (m.cell_pushSquare (F.toHom hF') u).symm) rfl)⟩⟩

/-- A levelwise local equivalence is a local equivalence on coherent sections. -/
theorem isEquivalence_pushFunctor (hm : ∀ p a b, ((m.fn p).map a b).IsEquivalence)
    (x y : D.Section) : (m.pushFunctor x y).IsEquivalence where
  faithful := faithful_pushFunctor (fun p a b => (hm p a b).faithful) x y
  full := full_pushFunctor (fun p a b => (hm p a b).faithful) (fun p a b => (hm p a b).full) x y
  essSurj := essSurj_pushFunctor hm x y

end TwoDiagram

end FurtherProofs.CoherentSections
