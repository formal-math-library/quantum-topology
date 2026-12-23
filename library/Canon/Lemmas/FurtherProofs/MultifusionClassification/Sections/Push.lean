import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Gray

/-!
# Images of coherent sections under a strict transformation

A strict transformation from the restriction of a diagram carries coherent sections to coherent
sections.

## Main definitions

* `TwoDiagram.Mor.push`, `TwoDiagram.Mor.pushHom`, `TwoDiagram.Mor.pushHom₂`: the images of coherent
  sections and of their 1- and 2-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {P Q : Type u} [SmallCategory P] [SmallCategory Q]

namespace TwoDiagram.Mor

variable {r : Q ⥤ P} {D : TwoDiagram.{w, u} k P} {E : TwoDiagram.{w, u} k Q} (m : Mor r D E)

section

variable (x : D.Section) {q q' q'' : Q}

/-- The comparison of an image. -/
def pushMap (u : q ⟶ q') :
    E.onObj u (m.onObj q (x.obj (r.obj q))) ⟶ m.onObj q' (x.obj (r.obj q')) :=
  eqToHom (m.onObj_natural u _) ≫ m.app q' (x.map (r.map u))

theorem arr_pushMap (u : q ⟶ q') : arr (m.pushMap x u) = arr (m.app q' (x.map (r.map u))) :=
  arr_eqToHom_comp _ _

theorem arr_act_pushMap (u : q ⟶ q') (v : q' ⟶ q'') :
    arr (E.act v (m.pushMap x u)) = arr (m.app q'' (D.act (r.map v) (x.map (r.map u)))) :=
  (arr_act_congr _ v (m.arr_pushMap x u)).trans (m.arr_natural v _).symm

/-- The isomorphism of the composites of an image. -/
def pushComp (u : q ⟶ q') (v : q' ⟶ q'') : E.act v (m.pushMap x u) ≫ m.pushMap x v ≅
    eqToHom (E.onObj_comp u v _).symm ≫ m.pushMap x (u ≫ v) :=
  castIso (by rw [arr_comp, arr_act_pushMap, arr_pushMap, ← arr_comp, ← app_comp])
    (by rw [arr_eqToHom_comp, arr_pushMap]
        exact m.arr_app_congr ((x.arr_map_congr (r.map_comp u v)).trans
          (arr_eqToHom_comp (D.onObj_comp _ _ _).symm _).symm))
    (m.appIso q'' (x.comp (r.map u) (r.map v)))

theorem pushComp_heq (u : q ⟶ q') (v : q' ⟶ q'') : GrayCategories.cell (m.pushComp x u v).hom =
    GrayCategories.cell (((m.fn q'').map _ _).map (x.comp (r.map u) (r.map v)).hom) :=
  castIso_heq _ _ _

theorem cell_pushComp (u : q ⟶ q') (v : q' ⟶ q'') : cell (m.pushComp x u v).hom =
    mapFun (m.fn q'') (cell (x.comp (r.map u) (r.map v)).hom) :=
  cell_castIso _ _ _

/-- The image of a coherent section. -/
@[reducible]
def push : E.Section where
  obj q := m.onObj q (x.obj (r.obj q))
  map u := m.pushMap x u
  isEquivalence {_ q'} u := (isEquivalence_eqToHom _).comp
    (isEquivalence_map (m.fn q') (x.isEquivalence (r.map u)))
  comp u v := m.pushComp x u v
  assoc {q q' q'' q₃} u v w := by
    have h := congrArg (mapFun (m.fn q₃)) (x.assoc (r.map u) (r.map v) (r.map w))
    rw [map_mul, map_mul, mapFun_left, mapFun_right] at h
    have h₁ : cell (E.act₂ w (m.pushComp x u v).hom) =
        cell (((m.fn q₃).map _ _).map (D.act₂ (r.map w) (x.comp (r.map u) (r.map v)).hom)) :=
      cell_of_cell ((cell_act₂_congr _ w (m.pushComp_heq x u v)).trans (m.natural w _).symm)
    have h₂ : cell (m.pushComp x (u ≫ v) w).hom =
        mapFun (m.fn q₃) (cell (x.comp (r.map u ≫ r.map v) (r.map w)).hom) :=
      (m.cell_pushComp x _ _).trans (congrArg _ (cell_of_cell
        (x.cell_comp_congr (r.map_comp u v) rfl)))
    have h₃ : cell (m.pushComp x u (v ≫ w)).hom =
        mapFun (m.fn q₃) (cell (x.comp (r.map u) (r.map v ≫ r.map w)).hom) :=
      (m.cell_pushComp x _ _).trans (congrArg _ (cell_of_cell
        (x.cell_comp_congr rfl (r.map_comp v w))))
    have h₄ : arr (E.act w (E.act v (m.pushMap x u))) =
        arr (m.app q₃ (D.act (r.map w) (D.act (r.map v) (x.map (r.map u))))) :=
      (arr_act_congr _ w (m.arr_act_pushMap x u v)).trans (m.arr_natural w _).symm
    rw [h₁, h₂, h₃, right_arr (m.arr_pushMap x w), left_arr h₄, cell_pushComp]
    exact h

end

section

variable {x y z : D.Section} {q q' q'' : Q}

/-- The square of the image of a 1-morphism. -/
def pushSquare (f : x ⟶ y) (u : q ⟶ q') :
    E.act u (m.app q (f.app (r.obj q))) ≫ m.pushMap y u ≅
      m.pushMap x u ≫ m.app q' (f.app (r.obj q')) :=
  castIso (by rw [arr_comp, arr_pushMap, ← arr_natural, ← arr_comp, ← app_comp])
    (by rw [arr_comp, arr_pushMap, ← arr_comp, ← app_comp])
    (m.appIso q' (f.naturality (r.map u)))

theorem pushSquare_heq (f : x ⟶ y) (u : q ⟶ q') : GrayCategories.cell (m.pushSquare f u).hom =
    GrayCategories.cell (((m.fn q').map _ _).map (f.naturality (r.map u)).hom) :=
  castIso_heq _ _ _

theorem cell_pushSquare (f : x ⟶ y) (u : q ⟶ q') : cell (m.pushSquare f u).hom =
    mapFun (m.fn q') (cell (f.naturality (r.map u)).hom) :=
  cell_castIso _ _ _

/-- The image of a 1-morphism of coherent sections. -/
def pushHom (f : x ⟶ y) : m.push x ⟶ m.push y where
  app q := m.app q (f.app (r.obj q))
  naturality u := m.pushSquare f u
  comp {q q' q''} u v := by
    have h := congrArg (mapFun (m.fn q'')) (f.comp (r.map u) (r.map v))
    rw [map_mul, map_mul, map_mul, mapFun_left, mapFun_right, mapFun_left, mapFun_right] at h
    have h₁ : cell (E.act₂ v (m.pushSquare f u).hom) =
        cell (((m.fn q'').map _ _).map (D.act₂ (r.map v) (f.naturality (r.map u)).hom)) :=
      cell_of_cell ((cell_act₂_congr _ v (m.pushSquare_heq f u)).trans (m.natural v _).symm)
    have h₂ : cell (m.pushSquare f (u ≫ v)).hom =
        mapFun (m.fn q'') (cell (f.naturality (r.map u ≫ r.map v)).hom) :=
      (m.cell_pushSquare f _).trans (congrArg _ (cell_of_cell
        (f.cell_naturality_congr (r.map_comp u v))))
    have h₃ : arr (E.act v (E.act u (m.app q (f.app (r.obj q))))) =
        arr (m.app q'' (D.act (r.map v) (D.act (r.map u) (f.app (r.obj q))))) :=
      (arr_act_congr _ v (m.arr_natural u _).symm).trans (m.arr_natural v _).symm
    rw [h₁, h₂, right_arr (m.arr_pushMap y v), left_arr h₃, left_arr (m.arr_act_pushMap x u v),
      cell_pushSquare, cell_pushComp, cell_pushComp]
    exact h

/-- The image of a 2-morphism of coherent sections. -/
def pushHom₂ {f g : x ⟶ y} (η : f ⟶ g) : m.pushHom f ⟶ m.pushHom g :=
  Section.Hom₂.ofCells (fun q => ((m.fn q).map _ _).map (η.app (r.obj q))) fun {q q'} u => by
    have h := congrArg (mapFun (m.fn q')) (η.cell_naturality (r.map u))
    rw [map_mul, map_mul, mapFun_left, mapFun_right] at h
    refine (congrArg₂ (fun a b => a * b) ?_ (m.cell_pushSquare g u)).trans
      (h.trans (congrArg₂ (fun a b => a * b) (m.cell_pushSquare f u).symm ?_))
    · exact (DFunLike.congr_fun (right_arr (m.arr_pushMap y u)) _).trans
        (congrArg _ (cell_of_cell (m.natural u _).symm))
    · exact DFunLike.congr_fun (left_arr (m.arr_pushMap x u)).symm _

end

end TwoDiagram.Mor

end FurtherProofs.CoherentSections
