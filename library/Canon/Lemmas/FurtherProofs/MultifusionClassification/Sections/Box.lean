import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Tensor

/-!
# Products of 1- and 2-morphisms of coherent sections

## Main definitions

* `GrayDiagram.boxHom`, `GrayDiagram.boxMap`: products of 1- and 2-morphisms;
* `GrayDiagram.boxCompIso`: their comparison with composition.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (GrayBox arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {ι : Type}

namespace TwoDiagram

variable (D : TwoDiagram.{w, u} k P) {p q r : P}

/-- The image of a square of 1-morphisms. -/
def actSquare (u : p ⟶ q) {x x' x₁ x₁' : D.cat p} {f : x ⟶ x'} {f₁ : x₁ ⟶ x₁'} {s : x ⟶ x₁}
    {t : x' ⟶ x₁'} (α : f ≫ t ≅ s ≫ f₁) :
    D.act u f ≫ D.act u t ≅ D.act u s ≫ D.act u f₁ :=
  castIso (by rw [act_comp]) (by rw [act_comp]) (D.act₂Iso u α)

theorem actSquare_heq (u : p ⟶ q) {x x' x₁ x₁' : D.cat p} {f : x ⟶ x'} {f₁ : x₁ ⟶ x₁'} {s : x ⟶ x₁}
    {t : x' ⟶ x₁'} (α : f ≫ t ≅ s ≫ f₁) :
    GrayCategories.cell (D.actSquare u α).hom = GrayCategories.cell (D.act₂ u α.hom) :=
  castIso_heq _ _ _

theorem cell_actSquare (u : p ⟶ q) {x x' x₁ x₁' : D.cat p} {f : x ⟶ x'} {f₁ : x₁ ⟶ x₁'} {s : x ⟶ x₁}
    {t : x' ⟶ x₁'} (α : f ≫ t ≅ s ≫ f₁) :
    cell (D.actSquare u α).hom = cell (D.act₂ u α.hom) :=
  cell_castIso _ _ _

variable {D}

/-- The square of a composite, with other names for its ends. -/
def Section.Hom.compSquare {x y : D.Section} (f : x.Hom y) (u : p ⟶ q) (v : q ⟶ r) :
    D.act v (D.act u (f.app p)) ≫ eqToHom (D.onObj_comp u v (y.obj p)).symm ≫ y.map (u ≫ v) ≅
      (eqToHom (D.onObj_comp u v (x.obj p)).symm ≫ x.map (u ≫ v)) ≫ f.app r :=
  castIso (by rw [arr_comp, arr_eqToHom_comp, arr_comp, arr_act_act])
    (by rw [arr_comp, arr_eqToHom_comp, arr_comp]) (f.naturality (u ≫ v))

theorem Section.Hom.cell_compSquare {x y : D.Section} (f : x.Hom y) (u : p ⟶ q) (v : q ⟶ r) :
    cell (f.compSquare u v).hom = cell (f.naturality (u ≫ v)).hom :=
  cell_castIso _ _ _

/-- The square of a composite of 1-morphisms, with other names for its ends. -/
def Section.Hom.pasteSquare {x y z : D.Section} (f : x.Hom y) (g : y.Hom z) (u : p ⟶ q) :
    (D.act u (f.app p) ≫ D.act u (g.app p)) ≫ z.map u ≅ x.map u ≫ f.app q ≫ g.app q :=
  castIso (by rw [← act_comp]; rfl) rfl ((f.comp₁ g).naturality u)

theorem Section.Hom.cell_pasteSquare {x y z : D.Section} (f : x.Hom y) (g : y.Hom z) (u : p ⟶ q) :
    cell (f.pasteSquare g u).hom = left (D.act u (f.app p)) (cell (g.naturality u).hom) *
      right (g.app q) (cell (f.naturality u).hom) :=
  (cell_castIso _ _ _).trans (f.cell_comp₁ g u)

end TwoDiagram

namespace GrayDiagram

variable {D : GrayDiagram.{w, u} k P ι} {i j l m : ι}

section

variable {p q : P} (u : p ⟶ q) {x x' x₁ x₁' : (D.box p).hom i j} {y y' y₁ y₁' : (D.box p).hom j l}
  {f : x ⟶ x'} {f₁ : x₁ ⟶ x₁'} {s : x ⟶ x₁} {t : x' ⟶ x₁'} {g : y ⟶ y'} {g₁ : y₁ ⟶ y₁'}
  {s' : y ⟶ y₁} {t' : y' ⟶ y₁'}

theorem cell_act₂_boxInv (f : x ⟶ x') (g : y ⟶ y') (t : x' ⟶ x₁') (t' : y' ⟶ y₁') :
    cell ((D.hom i l).act₂ u ((D.box p).comp f g t t').inv) =
      boxInv (D.box q) ((D.hom i j).act u f) ((D.hom j l).act u g) ((D.hom i j).act u t)
        ((D.hom j l).act u t') :=
  cell_of_cell (GrayCategories.cell_inv (e := (D.hom i l).act₂Iso u ((D.box p).comp f g t t'))
    ((D.map u).comp f g t t'))

/-- Strict functors preserve products of squares. -/
theorem cell_act₂_boxSquareIso (α : f ≫ t ≅ s ≫ f₁) (β : g ≫ t' ≅ s' ≫ g₁) :
    cell ((D.hom i l).act₂ u (boxSquareIso (D.box p) α β).hom) =
      boxSquare (D.box q) ((D.hom i j).actSquare u α).hom ((D.hom j l).actSquare u β).hom := by
  rw [boxSquareIso, Iso.trans_hom, Iso.trans_hom, act₂_comp, act₂_comp, cell_comp, cell_comp,
    cell_act₂_comp, Iso.symm_hom, cell_act₂_boxInv, boxSquare]
  congr 2
  refine (cell_of_cell (cell_act₂_map D u _ _)).trans ?_
  exact cell_of_cell ((D.box q).map_congr (actSquare_heq (D.hom i j) u α).symm
    (actSquare_heq (D.hom j l) u β).symm)

end

variable {x x' : (D.hom i j).Section} {y y' : (D.hom j l).Section}

theorem arr_tensor_map (x : (D.hom i j).Section) (y : (D.hom j l).Section) {p q : P} (u : p ⟶ q) :
    arr ((tensor x y).map u) = arr ((D.box q).box (x.map u) (y.map u)) :=
  arr_eqToHom_comp _ _

/-- The square of a product of 1-morphisms of coherent sections. -/
def tensorSquare (f : x ⟶ x') (g : y ⟶ y') {p q : P} (u : p ⟶ q) :
    (D.hom i l).act u ((D.box p).box (f.app p) (g.app p)) ≫ (tensor x' y').map u ≅
      (tensor x y).map u ≫ (D.box q).box (f.app q) (g.app q) :=
  castIso (f' := (D.box q).box ((D.hom i j).act u (f.app p)) ((D.hom j l).act u (g.app p)) ≫
      (D.box q).box (x'.map u) (y'.map u))
    (g' := (D.box q).box (x.map u) (y.map u) ≫ (D.box q).box (f.app q) (g.app q))
    (by rw [arr_comp, arr_act_box, arr_tensor_map, arr_comp])
    (by rw [arr_comp, arr_tensor_map, arr_comp])
    (boxSquareIso (D.box q) (f.naturality u) (g.naturality u))

theorem cell_tensorSquare (f : x ⟶ x') (g : y ⟶ y') {p q : P} (u : p ⟶ q) :
    cell (tensorSquare f g u).hom =
      boxSquare (D.box q) (f.naturality u).hom (g.naturality u).hom := by
  rw [tensorSquare, cell_castIso, cell_boxSquareIso]

theorem tensorSquare_comp (f : x ⟶ x') (g : y ⟶ y') {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    left ((D.hom i l).act v ((D.hom i l).act u ((D.box p).box (f.app p) (g.app p))))
        (cell ((tensor x' y').comp u v).hom) * cell (tensorSquare f g (u ≫ v)).hom =
      right ((tensor x' y').map v) (cell ((D.hom i l).act₂ v (tensorSquare f g u).hom)) *
        left ((D.hom i l).act v ((tensor x y).map u)) (cell (tensorSquare f g v).hom) *
          right ((D.box r).box (f.app r) (g.app r)) (cell ((tensor x y).comp u v).hom) := by
  have h := boxSquare_comp (D.box r) ((D.hom i j).actSquare v (f.naturality u)).hom
    (f.naturality v).hom (f.compSquare u v).hom (x.comp u v).hom (x'.comp u v).hom (by
      rw [Section.Hom.cell_compSquare, cell_actSquare]; exact f.comp u v)
    ((D.hom j l).actSquare v (g.naturality u)).hom (g.naturality v).hom (g.compSquare u v).hom
    (y.comp u v).hom (y'.comp u v).hom (by
      rw [Section.Hom.cell_compSquare, cell_actSquare]; exact g.comp u v)
  have e₁ : arr ((D.hom i l).act v ((D.hom i l).act u ((D.box p).box (f.app p) (g.app p)))) =
      arr ((D.box r).box ((D.hom i j).act v ((D.hom i j).act u (f.app p)))
        ((D.hom j l).act v ((D.hom j l).act u (g.app p)))) :=
    (arr_act_congr _ v (arr_act_box D u _ _)).trans (arr_act_box D v _ _)
  have e₂ : arr ((D.hom i l).act v ((tensor x y).map u)) =
      arr ((D.box r).box ((D.hom i j).act v (x.map u)) ((D.hom j l).act v (y.map u))) :=
    (arr_act_congr _ v (arr_tensor_map x y u)).trans (arr_act_box D v _ _)
  have e₃ : cell (tensorSquare f g (u ≫ v)).hom =
      boxSquare (D.box r) (f.compSquare u v).hom (g.compSquare u v).hom :=
    (cell_tensorSquare f g (u ≫ v)).trans (boxSquare_congr _ (arr_act_act _ u v _)
      (arr_act_act _ u v _) (arr_eqToHom_comp _ _).symm (arr_eqToHom_comp _ _).symm
      (arr_eqToHom_comp _ _).symm (arr_eqToHom_comp _ _).symm rfl rfl (f.cell_compSquare u v).symm
      (g.cell_compSquare u v).symm)
  have e₄ : cell ((D.hom i l).act₂ v (tensorSquare f g u).hom) =
      boxSquare (D.box r) ((D.hom i j).actSquare v (f.naturality u)).hom
        ((D.hom j l).actSquare v (g.naturality u)).hom :=
    (cell_of_cell (cell_act₂_congr _ v (castIso_heq _ _ _))).trans (cell_act₂_boxSquareIso v _ _)
  rw [left_arr e₁, left_arr e₂, right_arr (arr_tensor_map x' y' v), e₃, e₄, cell_tensorSquare]
  exact (congrArg₂ (fun a b => left _ a * b) (cell_tensor_comp x' y' u v) rfl).trans
    (h.trans (congrArg (fun a => _ * right _ a) (cell_tensor_comp x y u v).symm))

/-- The product of two 1-morphisms of coherent sections. -/
def boxHom (f : x ⟶ x') (g : y ⟶ y') : tensor x y ⟶ tensor x' y' where
  app p := (D.box p).box (f.app p) (g.app p)
  naturality u := tensorSquare f g u
  comp u v := tensorSquare_comp f g u v

/-- The product of two 2-morphisms of coherent sections. -/
def boxMap {f f' : x ⟶ x'} {g g' : y ⟶ y'} (α : f ⟶ f') (β : g ⟶ g') :
    boxHom f g ⟶ boxHom f' g' :=
  Section.Hom₂.ofCells (fun p => (D.box p).map (α.app p) (β.app p)) fun {p q} u => by
    refine ((congrArg₂ (fun a b => a * b) ?_ (cell_tensorSquare f' g' u)).trans
      (boxSquare_natural (D.box q) (f.naturality u).hom (g.naturality u).hom (f'.naturality u).hom
        (g'.naturality u).hom ((D.hom i j).act₂ u (α.app p)) (α.app q)
        ((D.hom j l).act₂ u (β.app p)) (β.app q) (α.naturality u) (β.naturality u))).trans
      (congrArg₂ (fun a b => a * b) (cell_tensorSquare f g u).symm ?_)
    · rw [right_arr (arr_tensor_map x' y' u)]
      exact congrArg _ (cell_of_cell (cell_act₂_map D u _ _))
    · exact DFunLike.congr_fun (left_arr (arr_tensor_map x y u)).symm _

variable {x'' : (D.hom i j).Section} {y'' : (D.hom j l).Section}

/-- The comparison of products of 1-morphisms of coherent sections with composition. -/
def boxCompIso (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') :
    boxHom f g ≫ boxHom f' g' ≅ boxHom (f ≫ f') (g ≫ g') :=
  Section.isoOfCells (fun p => (D.box p).comp (f.app p) (g.app p) (f'.app p) (g'.app p))
    fun {p q} u => by
      have h := boxSquare_paste (D.box q) (f.naturality u).hom (f'.naturality u).hom
        (f.pasteSquare f' u).hom (f.cell_pasteSquare f' u) (g.naturality u).hom
        (g'.naturality u).hom (g.pasteSquare g' u).hom (g.cell_pasteSquare g' u)
      refine (congrArg₂ (fun a b => a * b) ?_ ?_).trans
        (h.trans (congrArg₂ (fun a b => a * b) ?_ ?_))
      · exact (DFunLike.congr_fun (right_arr (arr_tensor_map x'' y'' u)) _).trans
          (congrArg _ (cell_act₂_comp D u _ _ _ _))
      · exact (cell_tensorSquare (f ≫ f') (g ≫ g') u).trans (boxSquare_congr _
          (congrArg arr (act_comp _ u _ _)) (congrArg arr (act_comp _ u _ _)) rfl rfl rfl rfl rfl
          rfl (cell_castIso _ _ _).symm (cell_castIso _ _ _).symm)
      · refine Eq.trans ?_ (Section.Hom.cell_comp₁ (boxHom f g) (boxHom f' g') u).symm
        exact congrArg₂ (fun a b => a * b) ((congrArg _ (cell_tensorSquare f' g' u).symm).trans
          (DFunLike.congr_fun (left_arr (arr_act_box D u _ _)).symm _))
          (congrArg _ (cell_tensorSquare f g u).symm)
      · exact DFunLike.congr_fun (left_arr (arr_tensor_map x y u)).symm _

end GrayDiagram

end FurtherProofs.CoherentSections
