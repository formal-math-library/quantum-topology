import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Linear
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Push

/-!
# The strict 2-functor of coherent sections of a strict transformation

## Main definitions

* `TwoDiagram.Mor.pushFun`: the strict 2-functor.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {P Q : Type u} [SmallCategory P] [SmallCategory Q]

namespace TwoDiagram.Mor

variable {r : Q ⥤ P} {D : TwoDiagram.{w, u} k P} {E : TwoDiagram.{w, u} k Q} (m : Mor r D E)
  {x y z : D.Section}

theorem pushHom_id (x : D.Section) : m.pushHom (𝟙 x) = 𝟙 (m.push x) :=
  Section.hom_ext (fun q => (m.fn q).map_id _) fun {_ _} u =>
    (m.cell_pushSquare _ u).trans ((congrArg _ (Section.Hom.cell_id x _)).trans
      ((map_one _).trans (Section.Hom.cell_id _ u).symm))

theorem pushHom_comp (f : x ⟶ y) (g : y ⟶ z) : m.pushHom (f ≫ g) = m.pushHom f ≫ m.pushHom g :=
  Section.hom_ext (fun q => (m.fn q).map_comp _ _) fun {q q'} u => by
    refine (m.cell_pushSquare _ u).trans ((congrArg _ (Section.Hom.cell_comp₁ f g _)).trans ?_)
    rw [map_mul, mapFun_left, mapFun_right]
    refine (congrArg₂ (fun a b => a * b) ?_ ?_).trans
      (Section.Hom.cell_comp₁ (m.pushHom f) (m.pushHom g) u).symm
    · exact (DFunLike.congr_fun (left_arr (m.arr_natural u _)) _).trans
        (congrArg _ (m.cell_pushSquare g u).symm)
    · exact congrArg _ (m.cell_pushSquare f u).symm

/-- The functor on 1-morphisms of coherent sections. -/
def pushFunctor (x y : D.Section) : (x ⟶ y) ⥤ (m.push x ⟶ m.push y) where
  obj f := m.pushHom f
  map η := m.pushHom₂ η
  map_id _ := Section.hom₂_ext fun _ => CategoryTheory.Functor.map_id _ _
  map_comp _ _ := Section.hom₂_ext fun _ => CategoryTheory.Functor.map_comp _ _ _

theorem pushFunctor_linear (x y : D.Section) :
    (m.pushFunctor x y).Additive ∧ (m.pushFunctor x y).Linear k := by
  refine ⟨⟨fun {_ _ _ _} => Section.hom₂_ext fun q => ?_⟩,
    ⟨fun _ _ => Section.hom₂_ext fun q => ?_⟩⟩
  · have := ((m.fn q).linear (x.obj (r.obj q)) (y.obj (r.obj q))).1
    exact CategoryTheory.Functor.map_add _
  · have := ((m.fn q).linear (x.obj (r.obj q)) (y.obj (r.obj q))).2
    exact CategoryTheory.Functor.map_smul _ _ _

theorem pushHom₂_whiskerLeft (f : x ⟶ y) {g g' : y ⟶ z} (θ : g ⟶ g') :
    m.pushHom₂ (f ◁ θ) = eqToHom (m.pushHom_comp f g) ≫ m.pushHom f ◁ m.pushHom₂ θ ≫
      eqToHom (m.pushHom_comp f g').symm :=
  Section.hom₂_ext fun q => cell_injective (by
    rw [Section.cell_app_eqToHom]
    have h := mapFun_left (m.fn q) (f.app (r.obj q)) (θ.app (r.obj q))
    rwa [left_cell, left_cell] at h)

theorem pushHom₂_whiskerRight {f f' : x ⟶ y} (η : f ⟶ f') (g : y ⟶ z) :
    m.pushHom₂ (η ▷ g) = eqToHom (m.pushHom_comp f g) ≫ m.pushHom₂ η ▷ m.pushHom g ≫
      eqToHom (m.pushHom_comp f' g).symm :=
  Section.hom₂_ext fun q => cell_injective (by
    rw [Section.cell_app_eqToHom]
    have h := mapFun_right (m.fn q) (g.app (r.obj q)) (η.app (r.obj q))
    rwa [right_cell, right_cell] at h)

variable [Finite (ConnectedComponents P)] [Finite (ConnectedComponents Q)]

/-- The strict 2-functor of coherent sections. -/
def pushFun : LinearTwoFun D.sections E.sections m.push where
  map x y := m.pushFunctor x y
  linear x y := m.pushFunctor_linear x y
  map_id x := m.pushHom_id x
  map_comp f g := m.pushHom_comp f g
  map_whiskerLeft f _ _ θ := m.pushHom₂_whiskerLeft f θ
  map_whiskerRight η g := m.pushHom₂_whiskerRight η g

end TwoDiagram.Mor

end FurtherProofs.CoherentSections
