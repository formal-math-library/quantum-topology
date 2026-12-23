import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Cone
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Carry
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.OverLift

/-!
# The squares of multiples of 1-morphisms of coherent sections

Let `F` be a functor to linear Gray categories over `E`. The action of an object of `E` on a
coherent section has squares that are made of interchanges and of the isomorphisms of the maps of
`F`.

## Main definitions

* `overObj`, `overApp`: the values of coherent sections and of their 1-morphisms;
* `overStep`, `overSquare`: their comparisons and squares;
* `overCarry`: the 2-morphisms between values are carried along the index category.

## Main results

* `cell_overSquare_centralAct`: the squares of the action of an object of `E`.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram MultifusionClassification

/-- 1-morphisms pass 2-morphisms between endomorphisms of the unit. -/
theorem right_mul_cross {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι)
    {i j : ι} (c : Cells (D.hom i i)) {z z' : D.EndUnit i} (η : z ⟶ z') {a b : D.hom i j}
    (m : a ⟶ b) : right m (tensorRight D a (c * cell η)) * cross D z' m =
      right m (tensorRight D a c) * cross D z m * left m (tensorRight D b (cell η)) := by
  have h := cross_natural_left D η m
  rw [right_arr (arr_left_unit D m), left_arr (arr_left_unit D m)] at h
  rw [map_mul, map_mul, mul_assoc, h, mul_assoc]

/-- A square passes 2-morphisms after its ends. -/
theorem left_mul_right {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b c d a' : B}
    {f : a ⟶ b} {m : b ⟶ c} {n : a ⟶ a'} {g : a' ⟶ c} (γ : f ≫ m ⟶ n ≫ g) {K K' : c ⟶ d}
    (κ : K ⟶ K') (x : Cells B) : left f (x * left m (cell κ)) * right K' (cell γ) =
      left f x * right K (cell γ) * left n (left g (cell κ)) := by
  have h := exchange γ κ
  rw [left_comp_apply, left_comp_apply] at h
  rw [map_mul, mul_assoc, h, mul_assoc]

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {P : Type u} [SmallCategory P]
  [Finite (ConnectedComponents P)] {F : P ⥤ CentralCat.{w, u} k ι E}
  (hF : ∀ {p q : P} (u : p ⟶ q) (i j : ι) (x y : (F.obj p).toGrayCat.hom i j),
    (((F.map u).functor.fn i j).map x y).Faithful) {i j : ι}

/-- The value of a coherent section. -/
abbrev overObj (x : (sectionsOver F hF).toGrayCat.hom i j) (p : P) : (F.obj p).toGrayCat.hom i j :=
  (valueOver F hF p).functor.obj i j x

variable {x y z : (sectionsOver F hF).toGrayCat.hom i j} (f : x ⟶ y) (g : y ⟶ z) {p q : P}
  (u : p ⟶ q)

/-- The value of a 1-morphism of coherent sections. -/
abbrev overApp (p : P) : overObj hF x p ⟶ overObj hF y p :=
  (((valueOver F hF p).functor.fn i j).map x y).obj f

/-- The comparison of the values of a coherent section. -/
def overStep (x : (sectionsOver F hF).toGrayCat.hom i j) :
    (F.map u).functor.obj i j (overObj hF x p) ⟶ overObj hF x q :=
  Section.map x u

/-- The squares of a 1-morphism of coherent sections. -/
def overSquare : (((F.map u).functor.fn i j).map _ _).obj (overApp hF f p) ≫ overStep hF u y ≅
    overStep hF u x ≫ overApp hF f q :=
  Section.Hom.naturality f u

theorem cell_overSquare_comp : cell (overSquare hF (f ≫ g) u).hom =
    left ((((F.map u).functor.fn i j).map _ _).obj (overApp hF f p))
        (cell (overSquare hF g u).hom) *
      right (overApp hF g q) (cell (overSquare hF f u).hom) :=
  Section.Hom.cell_comp₁ f g u

/-- The squares of the action of an object. -/
theorem cell_overSquare_centralAct (e : E) :
    cell (overSquare hF ((centralAct (sectionsOver F hF) x).obj e) u).hom =
      right (overStep hF u x) (tensorRight (F.obj q).toGrayCat
        ((F.map u).functor.obj i j (overObj hF x p)) (cell (compatIso (F.map u) i e).hom)) *
        cross (F.obj q).toGrayCat (((F.obj q).central.fn i).obj e) (overStep hF u x) := by
  refine (cell_actRight_naturality (F := F ⋙ underlying k ι E) hF ((sectionsFn F hF i).obj e) x
    u).trans ?_
  exact congrArg (fun a => right (overStep hF u x) (tensorRight (F.obj q).toGrayCat _ a) *
    cross (F.obj q).toGrayCat (((F.obj q).central.fn i).obj e) (overStep hF u x))
      (cell_centralSquare F hF i e u)

/-- The values of the action of an object. -/
theorem overApp_centralAct (e : E) (p : P) :
    overApp hF ((centralAct (sectionsOver F hF) x).obj e) p =
      (centralAct (F.obj p) (overObj hF x p)).obj e :=
  Functor.congr_obj ((valueOver F hF p).functor.actRight_comp_fn x) _

variable (x) in
/-- The values of the action of a morphism. -/
theorem cell_map_centralAct {e e' : E} (m : e ⟶ e') (p : P) :
    cell ((((valueOver F hF p).functor.fn i j).map x x).map
        ((centralAct (sectionsOver F hF) x).map m)) =
      cell ((centralAct (F.obj p) (overObj hF x p)).map m) := by
  have h : cell ((centralAct (sectionsOver F hF) x).map m) =
      tensorRight (sectionsOver F hF).toGrayCat x (cell ((sectionsFn F hF i).map m)) :=
    cell_actRight _ _ _
  have h' : cell ((centralAct (F.obj p) (overObj hF x p)).map m) =
      tensorRight (F.obj p).toGrayCat (overObj hF x p) (cell (((F.obj p).central.fn i).map m)) :=
    cell_actRight _ _ _
  refine (congrArg (mapFun ((valueOver F hF p).functor.fn i j)) h).trans (Eq.trans ?_ h'.symm)
  exact mapFun_tensorRight (valueOver F hF p).functor x _

/-- The values of a multiple. -/
theorem overApp_multiple (e : E) (p : P) :
    overApp hF (f ≫ (centralAct (sectionsOver F hF) y).obj e) p =
      overApp hF f p ≫ (centralAct (F.obj p) (overObj hF y p)).obj e :=
  (((valueOver F hF p).functor.fn i j).map_comp f _).trans
    (congrArg (overApp hF f p ≫ ·) (overApp_centralAct hF e p))

/-! ### The 2-morphisms -/

/-- The 2-morphisms between values are carried along the index category. -/
noncomputable def overCarry (f f' : x ⟶ y) :
    (overApp hF f p ⟶ overApp hF f' p) →ₗ[k] (overApp hF f q ⟶ overApp hF f' q) :=
  Section.carry f f' u

theorem cell_overCarry (f f' : x ⟶ y) (η : overApp hF f p ⟶ overApp hF f' p) :
    right (overStep hF u y) (mapFun ((F.map u).functor.fn i j) (cell η)) *
        cell (overSquare hF f' u).hom =
      cell (overSquare hF f u).hom * left (overStep hF u x) (cell (overCarry hF u f f' η)) :=
  Section.cell_carry f f' u η

variable {f} {f' : x ⟶ y}

theorem eq_overCarry {η : overApp hF f p ⟶ overApp hF f' p} {θ : overApp hF f q ⟶ overApp hF f' q}
    (h : right (overStep hF u y) (mapFun ((F.map u).functor.fn i j) (cell η)) *
        cell (overSquare hF f' u).hom =
      cell (overSquare hF f u).hom * left (overStep hF u x) (cell θ)) :
    overCarry hF u f f' η = θ :=
  Section.eq_carry u h

/-- A family of 2-morphisms that is preserved is a 2-morphism of coherent sections. -/
theorem exists_map_eq (η : ∀ p, overApp hF f p ⟶ overApp hF f' p)
    (h : ∀ {p q : P} (u : p ⟶ q), overCarry hF u f f' (η p) = η q) :
    ∃ θ : f ⟶ f', ∀ p, (((valueOver F hF p).functor.fn i j).map x y).map θ = η p :=
  ⟨Section.ofCarry η h, fun _ => rfl⟩

theorem overCarry_map (η : f ⟶ f') :
    overCarry hF u f f' ((((valueOver F hF p).functor.fn i j).map x y).map η) =
      (((valueOver F hF q).functor.fn i j).map x y).map η :=
  Section.carry_app u η

theorem over_map_injective {η θ : f ⟶ f'}
    (h : ∀ p, (((valueOver F hF p).functor.fn i j).map x y).map η =
      (((valueOver F hF p).functor.fn i j).map x y).map θ) : η = θ :=
  Section.hom₂_ext h

end FurtherProofs.CoherentSections
