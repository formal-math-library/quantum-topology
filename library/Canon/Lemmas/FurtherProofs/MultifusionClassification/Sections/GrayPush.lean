import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.GrayCat
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.PushFun

/-!
# Strict functors between linear Gray categories of coherent sections

## Main definitions

* `GrayDiagram.Mor r D E`: strict transformations to `E` from the restriction of `D` along `r`;
* `GrayDiagram.Mor.push`: the strict functor of linear Gray categories of coherent sections.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (GrayBox arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {ι : Type}

section

variable {G H : GrayBox.{w, u} k ι} (Φ : GrayBox.Hom G H fun i => i) {i j l : ι}

theorem mapFun_boxComp {x x' x'' : G.hom i j} {y y' y'' : G.hom j l} (f : x ⟶ x') (g : y ⟶ y')
    (f' : x' ⟶ x'') (g' : y' ⟶ y'') : mapFun (Φ.fn i l) (boxComp G f g f' g') =
      boxComp H (((Φ.fn i j).map _ _).obj f) (((Φ.fn j l).map _ _).obj g)
        (((Φ.fn i j).map _ _).obj f') (((Φ.fn j l).map _ _).obj g') :=
  cell_of_cell (Φ.comp f g f' g')

theorem mapFun_boxInv {x x' x'' : G.hom i j} {y y' y'' : G.hom j l} (f : x ⟶ x') (g : y ⟶ y')
    (f' : x' ⟶ x'') (g' : y' ⟶ y'') : mapFun (Φ.fn i l) (boxInv G f g f' g') =
      boxInv H (((Φ.fn i j).map _ _).obj f) (((Φ.fn j l).map _ _).obj g)
        (((Φ.fn i j).map _ _).obj f') (((Φ.fn j l).map _ _).obj g') :=
  cell_of_cell (GrayCategories.cell_inv (e := ((Φ.fn i l).map _ _).mapIso (G.comp f g f' g'))
    (Φ.comp f g f' g'))

theorem arr_fn_box {x x' : G.hom i j} {y y' : G.hom j l} (f : x ⟶ x') (g : y ⟶ y') :
    arr (((Φ.fn i l).map _ _).obj (G.box f g)) =
      arr (H.box (((Φ.fn i j).map _ _).obj f) (((Φ.fn j l).map _ _).obj g)) := by
  have h := Φ.map (𝟙 f) (𝟙 g)
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, G.map_id, H.map_id,
    CategoryTheory.Functor.map_id] at h

theorem boxInv_arr {x x' x'' a a' a'' : H.hom i j} {y y' y'' b b' b'' : H.hom j l}
    {f : x ⟶ x'} {g : y ⟶ y'} {f' : x' ⟶ x''} {g' : y' ⟶ y''} {p : a ⟶ a'} {q : b ⟶ b'}
    {p' : a' ⟶ a''} {q' : b' ⟶ b''} (hf : arr f = arr p) (hg : arr g = arr q)
    (hf' : arr f' = arr p') (hg' : arr g' = arr q') :
    boxInv H f g f' g' = boxInv H p q p' q' := by
  obtain ⟨rfl, rfl, hf, -⟩ := cell_eq_iff.1 hf
  obtain ⟨rfl, rfl, hg, -⟩ := cell_eq_iff.1 hg
  obtain ⟨-, rfl, hf', -⟩ := cell_eq_iff.1 hf'
  obtain ⟨-, rfl, hg', -⟩ := cell_eq_iff.1 hg'
  rw [eq_of_heq hf, eq_of_heq hg, eq_of_heq hf', eq_of_heq hg']

/-- Strict functors preserve products of triangles. -/
theorem mapFun_boxTriangle {x₀ x₁ x₂ : G.hom i j} {y₀ y₁ y₂ : G.hom j l} {s₁ : x₀ ⟶ x₁}
    {s₂ : x₁ ⟶ x₂} {s : x₀ ⟶ x₂} {t₁ : y₀ ⟶ y₁} {t₂ : y₁ ⟶ y₂} {t : y₀ ⟶ y₂} (σ : s₁ ≫ s₂ ⟶ s)
    (τ : t₁ ≫ t₂ ⟶ t) {a₀ a₁ a₂ : H.hom i j} {b₀ b₁ b₂ : H.hom j l} {m₁ : a₀ ⟶ a₁}
    {m₂ : a₁ ⟶ a₂} {m : a₀ ⟶ a₂} {n₁ : b₀ ⟶ b₁} {n₂ : b₁ ⟶ b₂} {n : b₀ ⟶ b₂} {σ' : m₁ ≫ m₂ ⟶ m}
    {τ' : n₁ ≫ n₂ ⟶ n} (h₁ : arr (((Φ.fn i j).map _ _).obj s₁) = arr m₁)
    (h₂ : arr (((Φ.fn i j).map _ _).obj s₂) = arr m₂)
    (e₁ : arr (((Φ.fn j l).map _ _).obj t₁) = arr n₁)
    (e₂ : arr (((Φ.fn j l).map _ _).obj t₂) = arr n₂)
    (hσ : GrayCategories.cell (((Φ.fn i j).map _ _).map σ) = GrayCategories.cell σ')
    (hτ : GrayCategories.cell (((Φ.fn j l).map _ _).map τ) = GrayCategories.cell τ') :
    mapFun (Φ.fn i l) (boxTriangle G σ τ) = boxTriangle H σ' τ' := by
  rw [boxTriangle, boxTriangle, map_mul, mapFun_boxComp, boxComp_arr H h₁ e₁ h₂ e₂, mapFun_cell]
  exact congrArg _ (cell_of_cell ((Φ.map σ τ).trans (H.map_congr hσ hτ)))

/-- Strict functors preserve products of squares. -/
theorem mapFun_boxSquare {x x' x₁ x₁' : G.hom i j} {y y' y₁ y₁' : G.hom j l} {f : x ⟶ x'}
    {f₁ : x₁ ⟶ x₁'} {s : x ⟶ x₁} {t : x' ⟶ x₁'} {g : y ⟶ y'} {g₁ : y₁ ⟶ y₁'} {s' : y ⟶ y₁}
    {t' : y' ⟶ y₁'} (α : f ≫ t ⟶ s ≫ f₁) (β : g ≫ t' ⟶ s' ≫ g₁) {a a' a₁ a₁' : H.hom i j}
    {b b' b₁ b₁' : H.hom j l} {p : a ⟶ a'} {p₁ : a₁ ⟶ a₁'} {m : a ⟶ a₁} {n : a' ⟶ a₁'} {q : b ⟶ b'}
    {q₁ : b₁ ⟶ b₁'} {m' : b ⟶ b₁} {n' : b' ⟶ b₁'} {α' : p ≫ n ⟶ m ≫ p₁} {β' : q ≫ n' ⟶ m' ≫ q₁}
    (hf : arr (((Φ.fn i j).map _ _).obj f) = arr p) (hg : arr (((Φ.fn j l).map _ _).obj g) = arr q)
    (ht : arr (((Φ.fn i j).map _ _).obj t) = arr n)
    (ht' : arr (((Φ.fn j l).map _ _).obj t') = arr n')
    (hs : arr (((Φ.fn i j).map _ _).obj s) = arr m)
    (hs' : arr (((Φ.fn j l).map _ _).obj s') = arr m')
    (hf₁ : arr (((Φ.fn i j).map _ _).obj f₁) = arr p₁)
    (hg₁ : arr (((Φ.fn j l).map _ _).obj g₁) = arr q₁)
    (hα : GrayCategories.cell (((Φ.fn i j).map _ _).map α) = GrayCategories.cell α')
    (hβ : GrayCategories.cell (((Φ.fn j l).map _ _).map β) = GrayCategories.cell β') :
    mapFun (Φ.fn i l) (boxSquare G α β) = boxSquare H α' β' := by
  rw [boxSquare, boxSquare, map_mul, map_mul, mapFun_boxComp, mapFun_boxInv,
    boxComp_arr H hf hg ht ht', boxInv_arr hs hs' hf₁ hg₁, mapFun_cell]
  exact congrArg (fun a => _ * (a * _)) (cell_of_cell ((Φ.map α β).trans (H.map_congr hα hβ)))

end

variable {P Q : Type u} [SmallCategory P] [SmallCategory Q]

namespace GrayDiagram

/-- A strict transformation to a diagram of linear Gray categories from the restriction of another
one. -/
structure Mor (r : Q ⥤ P) (D : GrayDiagram.{w, u} k P ι) (E : GrayDiagram.{w, u} k Q ι) where
  /-- The strict functors. -/
  fn (q : Q) : GrayBox.Hom (D.box (r.obj q)) (E.box q) fun i => i
  /-- They are natural. -/
  natural {q q' : Q} (u : q ⟶ q') {i j : ι} {a b : (D.box (r.obj q)).hom i j} {f g : a ⟶ b}
    (η : f ⟶ g) :
    GrayCategories.cell ((((fn q').fn i j).map _ _).map ((D.hom i j).act₂ (r.map u) η)) =
      GrayCategories.cell ((E.hom i j).act₂ u ((((fn q).fn i j).map a b).map η))

namespace Mor

variable {r : Q ⥤ P} {D : GrayDiagram.{w, u} k P ι} {E : GrayDiagram.{w, u} k Q ι} (m : Mor r D E)
  {i j l : ι}

/-- The strict transformations of the diagrams of 2-categories of morphisms. -/
@[reducible]
def hom (i j : ι) : TwoDiagram.Mor r (D.hom i j) (E.hom i j) where
  onObj q := (m.fn q).obj i j
  fn q := (m.fn q).fn i j
  natural u := m.natural u

theorem push_unit (i : ι) : (m.hom i i).push (D.unit i) = E.unit i := by
  refine Section.ext_arr (fun {q q'} u => ?_) fun {q q' q''} u v => ?_
  · rw [TwoDiagram.Mor.arr_pushMap, arr_eqToHom]
    refine ((m.hom i i).arr_app_congr (arr_eqToHom ((D.map (r.map u)).obj_unit i))).trans ?_
    exact (congrArg arr (((m.fn q').fn i i).map_id _)).trans
      (congrArg (fun a => arr (𝟙 a)) ((m.fn q').obj_unit i))
  · rw [TwoDiagram.Mor.cell_pushComp, cell_unit_comp, cell_unit_comp, map_one]

theorem push_tensor (x : (D.hom i j).Section) (y : (D.hom j l).Section) :
    (m.hom i l).push (tensor x y) = tensor ((m.hom i j).push x) ((m.hom j l).push y) := by
  refine Section.ext_arr (fun {q q'} u => ?_) fun {q q' q''} u v => ?_
  · rw [TwoDiagram.Mor.arr_pushMap, arr_tensor_map]
    refine ((m.hom i l).arr_app_congr (arr_tensor_map x y _)).trans
      ((arr_fn_box (m.fn q') _ _).trans
      (arr_box_congr _ ?_ ?_))
    · exact ((m.hom i j).arr_pushMap x u).symm
    · exact ((m.hom j l).arr_pushMap y u).symm
  · refine ((m.hom i l).cell_pushComp _ u v).trans ((congrArg _ (cell_tensor_comp x y _ _)).trans
      ((mapFun_boxTriangle (m.fn q'') _ _ ?_ ?_ ?_ ?_ ?_ ?_).trans (cell_tensor_comp _ _ u v).symm))
    · exact ((m.hom i j).arr_act_pushMap x u v).symm
    · exact ((m.hom i j).arr_pushMap x v).symm
    · exact ((m.hom j l).arr_act_pushMap y u v).symm
    · exact ((m.hom j l).arr_pushMap y v).symm
    · exact ((m.hom i j).pushComp_heq x u v).symm
    · exact ((m.hom j l).pushComp_heq y u v).symm

section

variable {x x' x'' : (D.hom i j).Section} {y y' y'' : (D.hom j l).Section}

theorem arr_pushHom_boxHom (f : x ⟶ x') (g : y ⟶ y') : arr ((m.hom i l).pushHom (boxHom f g)) =
    arr (boxHom ((m.hom i j).pushHom f) ((m.hom j l).pushHom g)) := by
  refine Section.arr_ext (m.push_tensor x y) (m.push_tensor x' y')
    (fun q => arr_fn_box (m.fn q) _ _)
    fun {q q'} u => ?_
  refine ((m.hom i l).cell_pushSquare _ u).trans ((congrArg _ (cell_tensorSquare f g _)).trans
    ((mapFun_boxSquare (m.fn q') _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans
      (cell_tensorSquare _ _ u).symm))
  · exact (m.hom i j).arr_natural u _
  · exact (m.hom j l).arr_natural u _
  · exact ((m.hom i j).arr_pushMap x' u).symm
  · exact ((m.hom j l).arr_pushMap y' u).symm
  · exact ((m.hom i j).arr_pushMap x u).symm
  · exact ((m.hom j l).arr_pushMap y u).symm
  · rfl
  · rfl
  · exact ((m.hom i j).pushSquare_heq f u).symm
  · exact ((m.hom j l).pushSquare_heq g u).symm

theorem cell_pushHom₂_boxCompIso (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') :
    GrayCategories.cell ((m.hom i l).pushHom₂ (boxCompIso f g f' g').hom) =
      GrayCategories.cell (boxCompIso ((m.hom i j).pushHom f) ((m.hom j l).pushHom g)
        ((m.hom i j).pushHom f') ((m.hom j l).pushHom g')).hom := by
  refine Section.cell_ext ?_ ?_ fun q => cell_of_cell ((m.fn q).comp _ _ _ _)
  · rw [(m.hom i l).pushHom_comp, arr_comp, arr_comp, m.arr_pushHom_boxHom, m.arr_pushHom_boxHom]
  · rw [m.arr_pushHom_boxHom, (m.hom i j).pushHom_comp, (m.hom j l).pushHom_comp]

end

variable [Finite (ConnectedComponents P)] [Finite (ConnectedComponents Q)]

/-- The strict functor of linear Gray categories of coherent sections. -/
def push : GrayBox.Hom D.sections E.sections fun i => i where
  obj i j := (m.hom i j).push
  fn i j := (m.hom i j).pushFun
  obj_unit i := m.push_unit i
  map _ _ := Section.cell_ext (m.arr_pushHom_boxHom _ _) (m.arr_pushHom_boxHom _ _) fun q =>
    cell_of_cell ((m.fn q).map _ _)
  comp f g f' g' := m.cell_pushHom₂_boxCompIso f g f' g'

end Mor

end GrayDiagram

end FurtherProofs.CoherentSections
