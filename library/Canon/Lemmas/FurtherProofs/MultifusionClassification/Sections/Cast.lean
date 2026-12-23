import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.BoxCells
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Diagram

/-!
# Isomorphisms of 1-morphisms along equalities of their ends

## Main definitions

* `castIso`: an isomorphism of 1-morphisms, with other names for their ends.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells
open GrayCategories (arr cell_eq_iff arr_comp)

section

variable {B : Type u} [Bicategory.{w, v} B] {a b c a' b' : B}

/-- An isomorphism of 1-morphisms, with other names for their ends. -/
def castIso {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : arr f = arr f') (hg : arr g = arr g')
    (e : f' ≅ g') : f ≅ g :=
  have aux (ha : a = a') (hb : b = b') : f ≅ g := by
    subst ha hb
    exact eqToIso (GrayCategories.dom_eq hf) ≪≫ e ≪≫ eqToIso (GrayCategories.dom_eq hg).symm
  aux (cell_eq_iff.1 hf).1 (cell_eq_iff.1 hf).2.1

theorem castIso_heq {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : arr f = arr f') (hg : arr g = arr g')
    (e : f' ≅ g') : GrayCategories.cell (castIso hf hg e).hom = GrayCategories.cell e.hom := by
  have h₁ := (cell_eq_iff.1 hf).1
  have h₂ := (cell_eq_iff.1 hf).2.1
  subst h₁ h₂
  change GrayCategories.cell (eqToHom (GrayCategories.dom_eq hf) ≫ e.hom ≫
    eqToHom (GrayCategories.dom_eq hg).symm) = _
  rw [GrayCategories.cell_eqToHom_comp, GrayCategories.cell_comp_eqToHom]

theorem cell_castIso {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : arr f = arr f') (hg : arr g = arr g')
    (e : f' ≅ g') : cell (castIso hf hg e).hom = cell e.hom :=
  cell_of_cell (castIso_heq hf hg e)

theorem arr_congr {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a') (hb : b = b') (h : f ≍ f') :
    arr f = arr f' := by
  subst ha hb; rw [eq_of_heq h]

theorem arr_eqToHom (h : a = b) : arr (eqToHom h) = arr (𝟙 b) := by
  subst h; rfl

theorem arr_comp_eqToHom [Bicategory.Strict B] (f : a ⟶ b) (h : b = c) :
    arr (f ≫ eqToHom h) = arr f := by
  subst h; rw [eqToHom_refl, Bicategory.Strict.comp_id]

theorem arr_eqToHom_comp [Bicategory.Strict B] (h : a = b) (f : b ⟶ c) :
    arr (eqToHom h ≫ f) = arr f := by
  subst h; rw [eqToHom_refl, Bicategory.Strict.id_comp]

theorem left_arr {f : a ⟶ b} {f' : a' ⟶ b'} (h : arr f = arr f') : left f = left f' :=
  left_heq (cell_eq_iff.1 h).1 (cell_eq_iff.1 h).2.1 (cell_eq_iff.1 h).2.2.1

theorem right_arr {f : a ⟶ b} {f' : a' ⟶ b'} (h : arr f = arr f') : right f = right f' :=
  right_heq (cell_eq_iff.1 h).1 (cell_eq_iff.1 h).2.1 (cell_eq_iff.1 h).2.2.1

end

section Products

variable {k : Type w} [Field k] {ι : Type} (G : GrayCategories.GrayBox.{w, u} k ι) {i j l : ι}

theorem boxRight_arr {y y' b b' : G.hom j l} {g : y ⟶ y'} {g' : b ⟶ b'} (h : arr g = arr g') :
    boxRight (i := i) G g = boxRight G g' :=
  boxRight_heq G g (cell_eq_iff.1 h).1 (cell_eq_iff.1 h).2.1 (cell_eq_iff.1 h).2.2.1

theorem boxLeft_arr {x x' a a' : G.hom i j} {f : x ⟶ x'} {f' : a ⟶ a'} (h : arr f = arr f') :
    boxLeft (l := l) G f = boxLeft G f' :=
  boxLeft_heq G f (cell_eq_iff.1 h).1 (cell_eq_iff.1 h).2.1 (cell_eq_iff.1 h).2.2.1

theorem boxComp_arr {x x' x'' a a' a'' : G.hom i j} {y y' y'' b b' b'' : G.hom j l}
    {f : x ⟶ x'} {g : y ⟶ y'} {f' : x' ⟶ x''} {g' : y' ⟶ y''} {p : a ⟶ a'} {q : b ⟶ b'}
    {p' : a' ⟶ a''} {q' : b' ⟶ b''} (hf : arr f = arr p) (hg : arr g = arr q)
    (hf' : arr f' = arr p') (hg' : arr g' = arr q') :
    boxComp G f g f' g' = boxComp G p q p' q' :=
  boxComp_congr G f g f' g' (cell_eq_iff.1 hf).1 (cell_eq_iff.1 hf).2.1 (cell_eq_iff.1 hf').2.1
    (cell_eq_iff.1 hg).1 (cell_eq_iff.1 hg).2.1 (cell_eq_iff.1 hg').2.1 (cell_eq_iff.1 hf).2.2.1
    (cell_eq_iff.1 hg).2.2.1 (cell_eq_iff.1 hf').2.2.1 (cell_eq_iff.1 hg').2.2.1

/-- Products of composable pairs of 2-morphisms. -/
theorem cell_map_mul {x x' a a' : G.hom i j} {y y' b b' : G.hom j l} {f f' : x ⟶ x'}
    {g g' : y ⟶ y'} {p p' : a ⟶ a'} {q q' : b ⟶ b'} (α : f ⟶ f') (β : g ⟶ g') (α' : p ⟶ p')
    (β' : q ⟶ q') (h : arr f' = arr p) (h' : arr g' = arr q) :
    cell (G.map α β) * cell (G.map α' β') =
      boxRight G g (cell α * cell α') * boxLeft G p' (cell β * cell β') := by
  obtain ⟨rfl, rfl, h, -⟩ := cell_eq_iff.1 h
  obtain ⟨rfl, rfl, h', -⟩ := cell_eq_iff.1 h'
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq h'
  rw [← cell_comp, ← G.map_comp, cell_map, cell_comp, cell_comp]

/-- Products of three composable pairs of 2-morphisms. -/
theorem cell_map_mul_mul {x x' a a' c c' : G.hom i j} {y y' b b' d d' : G.hom j l} {f f' : x ⟶ x'}
    {g g' : y ⟶ y'} {p p' : a ⟶ a'} {q q' : b ⟶ b'} {r r' : c ⟶ c'} {s s' : d ⟶ d'} (α : f ⟶ f')
    (β : g ⟶ g') (α' : p ⟶ p') (β' : q ⟶ q') (α'' : r ⟶ r') (β'' : s ⟶ s') (h : arr f' = arr p)
    (h' : arr g' = arr q) (e : arr p' = arr r) (e' : arr q' = arr s) :
    cell (G.map α β) * (cell (G.map α' β') * cell (G.map α'' β'')) =
      boxRight G g (cell α * cell α' * cell α'') *
        boxLeft G r' (cell β * cell β' * cell β'') := by
  obtain ⟨rfl, rfl, h, -⟩ := cell_eq_iff.1 h
  obtain ⟨rfl, rfl, h', -⟩ := cell_eq_iff.1 h'
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq h'
  rw [← mul_assoc, ← cell_comp, ← G.map_comp, cell_map_mul G _ _ _ _ e e', cell_comp, cell_comp]

end Products

namespace TwoDiagram

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] (D : TwoDiagram.{w, u} k P)
  {p q r : P} (u : p ⟶ q) (v : q ⟶ r) {a b c a' b' : D.cat p}

theorem arr_act_comp (f : a ⟶ b) (g : b ⟶ c) :
    arr (D.act u (f ≫ g)) = arr (D.act u f) * arr (D.act u g) := by
  rw [act_comp, arr_comp]

theorem arr_act_congr {f : a ⟶ b} {f' : a' ⟶ b'} (h : arr f = arr f') :
    arr (D.act u f) = arr (D.act u f') := by
  obtain ⟨rfl, rfl, h, -⟩ := cell_eq_iff.1 h
  rw [eq_of_heq h]

theorem arr_act_act (f : a ⟶ b) : arr (D.act (u ≫ v) f) = arr (D.act v (D.act u f)) :=
  arr_congr (D.onObj_comp u v a) (D.onObj_comp u v b) (D.heq_act u v f)

theorem cell_act₂_congr {f g : a ⟶ b} {f' g' : a' ⟶ b'} {η : f ⟶ g} {η' : f' ⟶ g'}
    (h : GrayCategories.cell η = GrayCategories.cell η') :
    GrayCategories.cell (D.act₂ u η) = GrayCategories.cell (D.act₂ u η') :=
  GrayCategories.cell_map_congr (D.fn u) h

end TwoDiagram

end FurtherProofs.CoherentSections
