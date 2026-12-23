import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.GrayPush

/-!
# Constant coherent sections

## Main definitions

* `GrayDiagram.Cone G D`: strict cones from a linear Gray category to a diagram;
* `GrayDiagram.Cone.const`: the strict functor to constant coherent sections.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (GrayBox arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {ι : Type} {P : Type u} [SmallCategory P]

section

variable (G : GrayBox.{w, u} k ι) {i j l : ι}

theorem boxComp_eqToHom_left {x x' x'' : G.hom i j} {y y' y'' : G.hom j l} (f : x ⟶ x')
    (g : y ⟶ y') (h : x' = x'') (g' : y' ⟶ y'') : boxComp G f g (eqToHom h) g' = 1 := by
  subst h; exact boxComp_id_left G f g g'

theorem boxComp_eqToHom_right {x x' x'' : G.hom i j} {y y' y'' : G.hom j l} (f : x ⟶ x')
    (h : y = y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') : boxComp G f (eqToHom h) f' g' = 1 := by
  subst h; exact boxComp_id_right G f f' g'

/-- The product of two trivial triangles. -/
theorem boxTriangle_one {x₀ x₁ x₂ : G.hom i j} {y₀ y₁ y₂ : G.hom j l} {s₁ : x₀ ⟶ x₁}
    {s₂ : x₁ ⟶ x₂} {s : x₀ ⟶ x₂} {t₁ : y₀ ⟶ y₁} {t₂ : y₁ ⟶ y₂} {t : y₀ ⟶ y₂} (σ : s₁ ≫ s₂ ⟶ s)
    (τ : t₁ ≫ t₂ ⟶ t) (h : boxComp G s₁ t₁ s₂ t₂ = 1) (hσ : cell σ = 1) (hτ : cell τ = 1) :
    boxTriangle G σ τ = 1 := by
  rw [boxTriangle, h, cell_map, hσ, hτ, map_one, map_one, one_mul, one_mul]

/-- The product of two trivial squares. -/
theorem boxSquare_eq_one {x x' x₁ x₁' : G.hom i j} {y y' y₁ y₁' : G.hom j l} {f : x ⟶ x'}
    {f₁ : x₁ ⟶ x₁'} {s : x ⟶ x₁} {t : x' ⟶ x₁'} {g : y ⟶ y'} {g₁ : y₁ ⟶ y₁'} {s' : y ⟶ y₁}
    {t' : y' ⟶ y₁'} (α : f ≫ t ⟶ s ≫ f₁) (β : g ≫ t' ⟶ s' ≫ g₁) (h : boxComp G f g t t' = 1)
    (h' : boxComp G s s' f₁ g₁ = 1) (hα : cell α = 1) (hβ : cell β = 1) :
    boxSquare G α β = 1 := by
  rw [boxSquare, h, GrayDiagram.boxInv_eq_one G h', cell_map, hα, hβ, map_one, map_one, one_mul,
    one_mul, one_mul]

end

namespace TwoDiagram

/-- A strict cone over a diagram of 2-categories. -/
structure Cone (B : LinearTwoCat.{w, u} k) (D : TwoDiagram.{w, u} k P) where
  /-- The maps of objects. -/
  onObj (p : P) : B → D.cat p
  /-- The 2-functors. -/
  fn (p : P) : LinearTwoFun B (D.cat p) (onObj p)
  /-- They commute with the 2-functors of the diagram. -/
  natural {p q : P} (u : p ⟶ q) {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    GrayCategories.cell (D.act₂ u (((fn p).map a b).map η)) =
      GrayCategories.cell (((fn q).map a b).map η)

namespace Cone

variable {B : LinearTwoCat.{w, u} k} {D : TwoDiagram.{w, u} k P} (c : Cone B D) {p q : P}

theorem onObj_natural (u : p ⟶ q) (a : B) : D.onObj u (c.onObj p a) = c.onObj q a :=
  (cell_eq_iff.1 (c.natural u (𝟙 (𝟙 a)))).1

theorem arr_natural (u : p ⟶ q) {a b : B} (f : a ⟶ b) :
    arr (D.act u (((c.fn p).map a b).obj f)) = arr (((c.fn q).map a b).obj f) := by
  have h := c.natural u (𝟙 f)
  rwa [CategoryTheory.Functor.map_id, act₂_id, CategoryTheory.Functor.map_id] at h

/-- The constant coherent section of an object. -/
@[reducible]
def const (a : B) : D.Section where
  obj p := c.onObj p a
  map u := eqToHom (c.onObj_natural u a)
  isEquivalence _ := isEquivalence_eqToHom _
  comp _ _ := eqToIso (by rw [act_eqToHom, eqToHom_trans, eqToHom_trans])
  assoc u v w := by
    rw [eqToIso.hom, eqToIso.hom, eqToIso.hom, eqToIso.hom, cell_eqToHom, cell_eqToHom,
      cell_eqToHom, map_one, cell_act₂_eqToHom, map_one]

theorem cell_const_comp (a : B) {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    cell ((c.const a).comp u v).hom = 1 := by
  rw [eqToIso.hom, cell_eqToHom]

/-- The constant 1-morphism of coherent sections. -/
def constHom {a b : B} (f : a ⟶ b) : c.const a ⟶ c.const b where
  app p := ((c.fn p).map a b).obj f
  naturality u := eqToIso (GrayCategories.dom_eq (θ := 𝟙 _) (θ' := 𝟙 _) (by
    change arr _ = arr _
    rw [arr_comp_eqToHom, arr_eqToHom_comp, c.arr_natural]))
  comp u v := by
    rw [c.cell_const_comp, c.cell_const_comp, eqToIso.hom, eqToIso.hom, eqToIso.hom, cell_eqToHom,
      cell_eqToHom, cell_act₂_eqToHom, map_one, map_one, map_one, map_one, one_mul, one_mul]

theorem cell_constHom {a b : B} (f : a ⟶ b) {p q : P} (u : p ⟶ q) :
    cell ((c.constHom f).naturality u).hom = 1 := by
  rw [constHom, eqToIso.hom, cell_eqToHom]

/-- The constant 2-morphism of coherent sections. -/
def constHom₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : c.constHom f ⟶ c.constHom g :=
  Section.Hom₂.ofCells (fun p => ((c.fn p).map a b).map η) fun {p q} u => by
    rw [cell_constHom, cell_constHom, mul_one, one_mul, right_eqToHom_cell]
    exact (cell_of_cell (c.natural u η)).trans (left_eqToHom_cell (c.onObj_natural u a) _).symm

variable {a b d : B}

theorem constHom_id (a : B) : c.constHom (𝟙 a) = 𝟙 (c.const a) :=
  Section.hom_ext (fun p => (c.fn p).map_id a) fun {_ _} u =>
    (c.cell_constHom _ u).trans (Section.Hom.cell_id (c.const a) u).symm

theorem constHom_comp (f : a ⟶ b) (g : b ⟶ d) :
    c.constHom (f ≫ g) = c.constHom f ≫ c.constHom g :=
  Section.hom_ext (fun p => (c.fn p).map_comp f g) fun {p q} u => by
    refine (c.cell_constHom _ u).trans
      ((Section.Hom.cell_comp₁ (c.constHom f) (c.constHom g) u).trans ?_).symm
    rw [c.cell_constHom, c.cell_constHom, map_one, map_one, one_mul]

/-- The functor to constant 1-morphisms of coherent sections. -/
def constFunctor (a b : B) : (a ⟶ b) ⥤ (c.const a ⟶ c.const b) where
  obj f := c.constHom f
  map η := c.constHom₂ η
  map_id _ := Section.hom₂_ext fun _ => CategoryTheory.Functor.map_id _ _
  map_comp _ _ := Section.hom₂_ext fun _ => CategoryTheory.Functor.map_comp _ _ _

theorem constFunctor_linear (a b : B) :
    (c.constFunctor a b).Additive ∧ (c.constFunctor a b).Linear k := by
  refine ⟨⟨fun {_ _ _ _} => Section.hom₂_ext fun p => ?_⟩,
    ⟨fun _ _ => Section.hom₂_ext fun p => ?_⟩⟩
  · have := ((c.fn p).linear a b).1
    exact CategoryTheory.Functor.map_add _
  · have := ((c.fn p).linear a b).2
    exact CategoryTheory.Functor.map_smul _ _ _

theorem constHom₂_whiskerLeft (f : a ⟶ b) {g g' : b ⟶ d} (θ : g ⟶ g') :
    c.constHom₂ (f ◁ θ) = eqToHom (c.constHom_comp f g) ≫ c.constHom f ◁ c.constHom₂ θ ≫
      eqToHom (c.constHom_comp f g').symm :=
  Section.hom₂_ext fun p => cell_injective (by
    rw [Section.cell_app_eqToHom]
    have h := mapFun_left (c.fn p) f θ
    rwa [left_cell, left_cell] at h)

theorem constHom₂_whiskerRight {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ d) :
    c.constHom₂ (η ▷ g) = eqToHom (c.constHom_comp f g) ≫ c.constHom₂ η ▷ c.constHom g ≫
      eqToHom (c.constHom_comp f' g).symm :=
  Section.hom₂_ext fun p => cell_injective (by
    rw [Section.cell_app_eqToHom]
    have h := mapFun_right (c.fn p) g η
    rwa [right_cell, right_cell] at h)

/-- The strict 2-functor to constant coherent sections. -/
def constFun [Finite (ConnectedComponents P)] : LinearTwoFun B D.sections c.const where
  map x y := c.constFunctor x y
  linear x y := c.constFunctor_linear x y
  map_id x := c.constHom_id x
  map_comp f g := c.constHom_comp f g
  map_whiskerLeft f _ _ θ := c.constHom₂_whiskerLeft f θ
  map_whiskerRight η g := c.constHom₂_whiskerRight η g

end Cone

end TwoDiagram

namespace GrayDiagram

/-- A strict cone over a diagram of linear Gray categories. -/
structure Cone (G : GrayBox.{w, u} k ι) (D : GrayDiagram.{w, u} k P ι) where
  /-- The strict functors. -/
  fn (p : P) : GrayBox.Hom G (D.box p) fun i => i
  /-- They commute with the functors of the diagram. -/
  natural {p q : P} (u : p ⟶ q) {i j : ι} {a b : G.hom i j} {f g : a ⟶ b} (η : f ⟶ g) :
    GrayCategories.cell ((D.hom i j).act₂ u ((((fn p).fn i j).map a b).map η)) =
      GrayCategories.cell ((((fn q).fn i j).map a b).map η)

namespace Cone

variable {G : GrayBox.{w, u} k ι} {D : GrayDiagram.{w, u} k P ι} (c : Cone G D) {i j l : ι}

/-- The cones over the diagrams of 2-categories of morphisms. -/
@[reducible]
def hom (i j : ι) : TwoDiagram.Cone (G.hom i j) (D.hom i j) where
  onObj p := (c.fn p).obj i j
  fn p := (c.fn p).fn i j
  natural u := c.natural u

theorem const_unit (i : ι) : (c.hom i i).const (G.unit i) = D.unit i := by
  refine Section.ext_arr (fun {p q} u => ?_) fun {p q r} u v => ?_
  · rw [arr_eqToHom, arr_eqToHom]
    exact congrArg (fun a => arr (𝟙 a)) ((c.fn q).obj_unit i)
  · rw [TwoDiagram.Cone.cell_const_comp, cell_unit_comp]

theorem const_tensor (a : G.hom i j) (b : G.hom j l) :
    (c.hom i l).const (G.tensor a b) = tensor ((c.hom i j).const a) ((c.hom j l).const b) := by
  refine Section.ext_arr (fun {p q} u => ?_) fun {p q r} u v => ?_
  · rw [arr_eqToHom, arr_tensor_map, arr_box_congr _ (arr_eqToHom _) (arr_eqToHom _),
      (D.box q).box_id]
    exact congrArg (fun a => arr (𝟙 a)) ((c.fn q).obj_tensor a b)
  · refine ((c.hom i l).cell_const_comp _ u v).trans (Eq.trans ?_ (cell_tensor_comp _ _ u v).symm)
    refine (boxTriangle_one _ _ _ ?_ ((c.hom i j).cell_const_comp a u v)
      ((c.hom j l).cell_const_comp b u v)).symm
    exact boxComp_eqToHom_left _ _ _ ((c.hom i j).onObj_natural v a) _

theorem arr_constHom_box {a a' : G.hom i j} {b b' : G.hom j l} (f : a ⟶ a') (g : b ⟶ b') :
    arr ((c.hom i l).constHom (G.box f g)) =
      arr (boxHom ((c.hom i j).constHom f) ((c.hom j l).constHom g)) := by
  refine Section.arr_ext (c.const_tensor a b) (c.const_tensor a' b')
    (fun p => arr_fn_box (c.fn p) _ _) fun {p q} u => ?_
  refine ((c.hom i l).cell_constHom _ u).trans (Eq.trans ?_ (cell_tensorSquare _ _ u).symm)
  exact (boxSquare_eq_one _ _ _
    (boxComp_eqToHom_left _ _ _ ((c.hom i j).onObj_natural u a') _)
    (boxComp_eqToHom_right _ _ ((c.hom j l).onObj_natural u b) _ _)
    ((c.hom i j).cell_constHom f u) ((c.hom j l).cell_constHom g u)).symm

theorem cell_constHom₂_comp {a a' a'' : G.hom i j} {b b' b'' : G.hom j l} (f : a ⟶ a')
    (g : b ⟶ b') (f' : a' ⟶ a'') (g' : b' ⟶ b'') :
    GrayCategories.cell ((c.hom i l).constHom₂ (G.comp f g f' g').hom) =
      GrayCategories.cell (boxCompIso ((c.hom i j).constHom f) ((c.hom j l).constHom g)
        ((c.hom i j).constHom f') ((c.hom j l).constHom g')).hom := by
  refine Section.cell_ext ?_ ?_ fun p => cell_of_cell ((c.fn p).comp _ _ _ _)
  · rw [(c.hom i l).constHom_comp, arr_comp, arr_comp, c.arr_constHom_box, c.arr_constHom_box]
  · rw [c.arr_constHom_box, (c.hom i j).constHom_comp, (c.hom j l).constHom_comp]

/-- The strict functor to constant coherent sections. -/
def const [Finite (ConnectedComponents P)] : GrayBox.Hom G D.sections fun i => i where
  obj i j := (c.hom i j).const
  fn i j := (c.hom i j).constFun
  obj_unit i := c.const_unit i
  map _ _ := Section.cell_ext (c.arr_constHom_box _ _) (c.arr_constHom_box _ _) fun p =>
    cell_of_cell ((c.fn p).map _ _)
  comp f g f' g' := c.cell_constHom₂_comp f g f' g'

end Cone

end GrayDiagram

end FurtherProofs.CoherentSections
