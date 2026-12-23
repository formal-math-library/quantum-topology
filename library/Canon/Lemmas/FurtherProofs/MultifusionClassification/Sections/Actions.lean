import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Central
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.BoxWords
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.SectionsCat

/-!
# Endomorphisms of the unit section act on coherent sections

## Main definitions

* `halfIso`: an isomorphism between the two actions on a coherent section from its values.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (toBox arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {ι : Type}

theorem arr_castEnd {B : LinearTwoCat.{w, u} k} {a b : B} (h : a = b) (f : a ⟶ a) :
    arr ((LinearTwoCat.castEnd h).obj f) = arr f := by
  subst h; rfl

variable {P : Type u} [SmallCategory P]

theorem cell_naturality_arr {D : TwoDiagram.{w, u} k P} {x y x' y' : D.Section} {f : x ⟶ y}
    {f' : x' ⟶ y'} (h : arr f = arr f') {p q : P} (u : p ⟶ q) :
    cell (Section.Hom.naturality f u).hom = cell (Section.Hom.naturality f' u).hom := by
  obtain ⟨rfl, rfl, h, -⟩ := cell_eq_iff.1 h
  rw [eq_of_heq h]

variable [Finite (ConnectedComponents P)] {F : P ⥤ LinearGrayCat.{w, u} k ι}
  (hF : ∀ {p q : P} (u : p ⟶ q) (i j : ι) (x y : (F.obj p).hom i j),
    (((F.map u).fn i j).map x y).Faithful) {i j : ι}

/-- The comparison of the values of a coherent section. -/
abbrev sectionStep (x : (sectionsCat hF).hom i j) {p q : P} (u : p ⟶ q) :
    (F.map u).obj i j ((sectionsValue hF p).obj i j x) ⟶ (sectionsValue hF q).obj i j x :=
  Section.map x u

theorem arr_endMap (z : (sectionsCat hF).EndUnit i) {p q : P} (u : p ⟶ q) :
    arr (((GrayDiagram.ofFunctor F hF).hom i i).act u (Section.Hom.app z p)) =
      arr (((F.map u).endMap i).obj (z.app p)) :=
  (arr_castEnd _ _).symm

theorem cell_actRight_naturality (z : (sectionsCat hF).EndUnit i) (x : (sectionsCat hF).hom i j)
    {p q : P} (u : p ⟶ q) :
    cell (Section.Hom.naturality (((sectionsCat hF).actRight x).obj z) u).hom =
      right (sectionStep hF x u) (tensorRight (F.obj q) ((F.map u).obj i j (x.obj p))
        (cell (z.naturality u).hom)) * cross (F.obj q) (z.app q) (sectionStep hF x u) := by
  refine (cell_naturality_arr (f' := GrayDiagram.boxHom z (𝟙 x)) (arr_castEnd _ _) u).trans
    ((GrayDiagram.cell_tensorSquare z (𝟙 x) u).trans ?_)
  exact boxSquare_toBox_left (F.obj q) (z.naturality u).hom (Section.Hom.naturality (𝟙 x) u).hom
    (arr_endMap hF z u) rfl (arr_eqToHom ((F.map u).obj_unit i))
    (arr_eqToHom ((F.map u).obj_unit i)) (congrArg arr (act_id _ u _)) rfl rfl rfl
    (Section.Hom.cell_id x u)

theorem cell_actLeft_naturality (z : (sectionsCat hF).EndUnit j) (x : (sectionsCat hF).hom i j)
    {p q : P} (u : p ⟶ q) :
    cell (Section.Hom.naturality (((sectionsCat hF).actLeft x).obj z) u).hom =
      right (sectionStep hF x u) (tensorLeft (F.obj q) ((F.map u).obj i j (x.obj p))
        (cell (z.naturality u).hom)) * crossInv (F.obj q) (sectionStep hF x u) (z.app q) := by
  refine (cell_naturality_arr (f' := GrayDiagram.boxHom (𝟙 x) z) (arr_castEnd _ _) u).trans
    ((GrayDiagram.cell_tensorSquare (𝟙 x) z u).trans ?_)
  exact boxSquare_toBox_right (F.obj q) (Section.Hom.naturality (𝟙 x) u).hom (z.naturality u).hom
    (arr_endMap hF z u) rfl (arr_eqToHom ((F.map u).obj_unit j))
    (arr_eqToHom ((F.map u).obj_unit j)) (congrArg arr (act_id _ u _)) rfl rfl rfl
    (Section.Hom.cell_id x u)

theorem cell_eqToIso_trans {B : Type*} [Bicategory B] {a b : B} {f f' g g' : a ⟶ b} (h : f' = f)
    (h' : g' = g) (η : f ≅ g) : cell (eqToIso h ≪≫ η ≪≫ (eqToIso h').symm).hom = cell η.hom := by
  subst h h'
  rw [eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.refl_symm, Iso.trans_refl]

/-- The value of a half-braiding at an object. -/
def halfApp (x : (sectionsCat hF).hom i j) (z : (sectionsCat hF).EndUnit i)
    (z' : (sectionsCat hF).EndUnit j) (p : P)
    (h : ((F.obj p).actRight ((sectionsValue hF p).obj i j x)).obj (z.app p) ≅
      ((F.obj p).actLeft ((sectionsValue hF p).obj i j x)).obj (z'.app p)) :
    (((sectionsValue hF p).fn i j).map x x).obj (((sectionsCat hF).actRight x).obj z) ≅
      (((sectionsValue hF p).fn i j).map x x).obj (((sectionsCat hF).actLeft x).obj z') :=
  eqToIso (Functor.congr_obj ((sectionsValue hF p).actRight_comp_fn x) z) ≪≫ h ≪≫
    (eqToIso (Functor.congr_obj ((sectionsValue hF p).actLeft_comp_fn x) z')).symm

theorem cell_halfApp (x : (sectionsCat hF).hom i j) (z : (sectionsCat hF).EndUnit i)
    (z' : (sectionsCat hF).EndUnit j) (p : P)
    (h : ((F.obj p).actRight ((sectionsValue hF p).obj i j x)).obj (z.app p) ≅
      ((F.obj p).actLeft ((sectionsValue hF p).obj i j x)).obj (z'.app p)) :
    cell (halfApp hF x z z' p h).hom = cell h.hom :=
  cell_eqToIso_trans _ _ _

/-- An isomorphism between the two actions on a coherent section from its values. -/
def halfIso (x : (sectionsCat hF).hom i j) (z : (sectionsCat hF).EndUnit i)
    (z' : (sectionsCat hF).EndUnit j)
    (h : ∀ p, ((F.obj p).actRight ((sectionsValue hF p).obj i j x)).obj (z.app p) ≅
      ((F.obj p).actLeft ((sectionsValue hF p).obj i j x)).obj (z'.app p))
    (h' : ∀ {p q : P} (u : p ⟶ q),
      right (sectionStep hF x u) (mapFun ((F.map u).fn i j) (cell (h p).hom)) *
          (right (sectionStep hF x u) (tensorLeft (F.obj q) ((F.map u).obj i j (x.obj p))
            (cell (z'.naturality u).hom)) * crossInv (F.obj q) (sectionStep hF x u) (z'.app q)) =
        right (sectionStep hF x u) (tensorRight (F.obj q) ((F.map u).obj i j (x.obj p))
          (cell (z.naturality u).hom)) * cross (F.obj q) (z.app q) (sectionStep hF x u) *
          left (sectionStep hF x u) (cell (h q).hom)) :
    ((sectionsCat hF).actRight x).obj z ≅ ((sectionsCat hF).actLeft x).obj z' :=
  Section.isoOfCells (fun p => halfApp hF x z z' p (h p)) fun {p q} u => by
    have e₁ := congrArg (fun a => right (sectionStep hF x u) (mapFun ((F.map u).fn i j) a))
      (cell_halfApp hF x z z' p (h p))
    have e₂ := congrArg (left (sectionStep hF x u)) (cell_halfApp hF x z z' q (h q))
    let m (a b : Cells ((F.obj q).hom i j)) := a * b
    exact (congrArg₂ m e₁ (cell_actLeft_naturality hF z' x u)).trans
      ((h' u).trans (congrArg₂ m (cell_actRight_naturality hF z x u) e₂).symm)

end FurtherProofs.CoherentSections
