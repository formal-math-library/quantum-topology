/-
Separable monads in a strict bicategory and maps of free modules over them.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Cells

/-!
# Separable monads and free modules

An object `x` of a strict bicategory with a separable monad `A : x ⟶ x` stands for the object
through which the monad splits.  The free right modules over `A` are the 1-morphisms `p ≫ A`, the
free left modules are the 1-morphisms `A ≫ u`.  All laws are equations of cells, without casts.

* `FurtherProofs.GrayCategories.Splitting B`: objects with separable monads.
* `FurtherProofs.GrayCategories.Splitting.IsRightLinear`,
  `FurtherProofs.GrayCategories.Splitting.IsLeftLinear`: maps of free modules.
* `FurtherProofs.GrayCategories.Splitting.exchange`: a map of right modules and a map of left
  modules side by side may be composed in either order.
* `FurtherProofs.GrayCategories.Splitting.rightAction`,
  `FurtherProofs.GrayCategories.Splitting.leftAction`: actions carried along isomorphisms.
-/

universe w v u

open CategoryTheory Bicategory

namespace FurtherProofs.GrayCategories

/-- An object with a separable monad, as the object through which the monad splits. -/
structure Splitting (B : Type u) [Bicategory.{w, v} B] where
  /-- The object. -/
  obj : B
  /-- Its identity. -/
  one : obj ⟶ obj
  /-- It is the identity. -/
  one_eq : one = 𝟙 obj
  /-- The monad. -/
  fn : obj ⟶ obj
  /-- Its square. -/
  sq : obj ⟶ obj
  /-- It is the square. -/
  sq_eq : sq = fn ≫ fn
  /-- The unit. -/
  unit : one ⟶ fn
  /-- The multiplication. -/
  mul : sq ⟶ fn
  /-- The unit is a left unit. -/
  unit_mul : (cell unit * arr fn) ++ cell mul = arr fn
  /-- The unit is a right unit. -/
  mul_unit : (arr fn * cell unit) ++ cell mul = arr fn
  /-- The multiplication is associative. -/
  mul_mul : (cell mul * arr fn) ++ cell mul = (arr fn * cell mul) ++ cell mul
  /-- The multiplication has a section that is a map of bimodules. -/
  separable : ∃ s : fn ⟶ sq, cell s ++ cell mul = arr fn ∧
    (arr fn * cell s) ++ (cell mul * arr fn) = cell mul ++ cell s ∧
    (cell s * arr fn) ++ (arr fn * cell mul) = cell mul ++ cell s

namespace Splitting

variable {B : Type u} [Bicategory.{w, v} B] {P Q : Splitting B}

/-- A splitting is determined by the cells of its unit and its multiplication. -/
theorem ext_cell {P P' : Splitting B} (h₁ : cell P.unit = cell P'.unit)
    (h₂ : cell P.mul = cell P'.mul) : P = P' := by
  obtain ⟨x, e, he, f, s, hs, i, m, _, _, _, _⟩ := P
  obtain ⟨x', e', he', f', s', hs', i', m', _, _, _, _⟩ := P'
  obtain ⟨rfl, -, h₃, h₄, h₅⟩ := cell_eq_iff.1 h₁
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  obtain rfl := eq_of_heq h₅
  obtain ⟨-, -, h₆, -, h₇⟩ := cell_eq_iff.1 h₂
  obtain rfl := eq_of_heq h₆
  obtain rfl := eq_of_heq h₇
  rfl

/-- A 2-morphism between free right modules that is a map of modules. -/
def IsRightLinear (P : Splitting B) {a : B} (p q : a ⟶ P.obj) {p' q' : a ⟶ P.obj} (t : p' ⟶ q') :
    Prop :=
  (cell t * arr P.fn) ++ (arr q * cell P.mul) = (arr p * cell P.mul) ++ cell t

/-- A 2-morphism between free left modules that is a map of modules. -/
def IsLeftLinear (P : Splitting B) {z : B} (u v : P.obj ⟶ z) {u' v' : P.obj ⟶ z} (s : u' ⟶ v') :
    Prop :=
  (arr P.fn * cell s) ++ (cell P.mul * arr v) = (cell P.mul * arr u) ++ cell s

/-- Composites of maps of free right modules. -/
theorem IsRightLinear.comp {a : B} {p q r p' q' r' : a ⟶ P.obj} {t : p' ⟶ q'} {t' : q' ⟶ r'}
    (h : P.IsRightLinear p q t) (h' : P.IsRightLinear q r t') : P.IsRightLinear p r (t ≫ t') := by
  rw [IsRightLinear, cell_comp, vert_horiz_arr_of _ rfl, vert_assoc, h', ← vert_assoc, h,
    vert_assoc]

/-- Composites of maps of free left modules. -/
theorem IsLeftLinear.comp {z : B} {u v r u' v' r' : P.obj ⟶ z} {s : u' ⟶ v'} {s' : v' ⟶ r'}
    (h : P.IsLeftLinear u v s) (h' : P.IsLeftLinear v r s') : P.IsLeftLinear u r (s ≫ s') := by
  rw [IsLeftLinear, cell_comp, arr_horiz_vert_of _ _ rfl, vert_assoc, h', ← vert_assoc, h,
    vert_assoc]

variable [Strict B]

/-- Maps of free right modules as solutions of an equation of 2-morphisms. -/
theorem isRightLinear_iff {a : B} {p q p' q' : a ⟶ P.obj} (hp : p' = p ≫ P.fn)
    (hq : q' = q ≫ P.fn) (t : p' ⟶ q') : P.IsRightLinear p q t ↔
      t ▷ P.fn ≫ eqToHom (by rw [hq, P.sq_eq, Strict.assoc]) ≫ q ◁ P.mul =
        eqToHom (by rw [hp, P.sq_eq, Strict.assoc]) ≫ p ◁ P.mul ≫ eqToHom hp.symm ≫ t ≫
          eqToHom hq := by
  refine Iff.trans ?_ ⟨fun h => cell_injective h, fun h => congrArg cell h⟩
  rw [IsRightLinear, cell_comp_eqToHom_comp, cell_whiskerRight, cell_whiskerLeft,
    cell_eqToHom_comp, cell_comp_eqToHom_comp, cell_comp_eqToHom, cell_whiskerLeft]

/-- Maps of free left modules as solutions of an equation of 2-morphisms. -/
theorem isLeftLinear_iff {z : B} {u v u' v' : P.obj ⟶ z} (hu : u' = P.fn ≫ u)
    (hv : v' = P.fn ≫ v) (s : u' ⟶ v') : P.IsLeftLinear u v s ↔
      P.fn ◁ s ≫ eqToHom (by rw [hv, P.sq_eq, Strict.assoc]) ≫ P.mul ▷ v =
        eqToHom (by rw [hu, P.sq_eq, Strict.assoc]) ≫ P.mul ▷ u ≫ eqToHom hu.symm ≫ s ≫
          eqToHom hv := by
  refine Iff.trans ?_ ⟨fun h => cell_injective h, fun h => congrArg cell h⟩
  rw [IsLeftLinear, cell_comp_eqToHom_comp, cell_whiskerRight, cell_whiskerLeft,
    cell_eqToHom_comp, cell_comp_eqToHom_comp, cell_comp_eqToHom, cell_whiskerRight]

/-- A map of free left modules is determined by its values on generators. -/
theorem IsLeftLinear.exists_eq {z : B} {u v u' v' : P.obj ⟶ z} {s : u' ⟶ v'}
    (h : P.IsLeftLinear u v s) (hu : u' = P.fn ≫ u) :
    ∃ s₀ : u ⟶ v', cell s = (arr P.fn * cell s₀) ++ (cell P.mul * arr v) := by
  refine ⟨eqToHom (by rw [P.one_eq, Strict.id_comp]) ≫ P.unit ▷ u ≫ eqToHom hu.symm ≫ s, ?_⟩
  rw [cell_eqToHom_comp, cell_comp_eqToHom_comp, arr_horiz_vert_of _ _ hu.symm, vert_assoc, h,
    ← vert_assoc, cell_whiskerRight, ← horiz_assoc, ← cell_whiskerLeft P.fn P.unit,
    ← vert_horiz_arr_of _ (by rw [P.sq_eq]), cell_whiskerLeft, P.mul_unit, ← arr_comp,
    arr_vert_of hu.symm]

/-- Maps of free right modules and maps of free left modules may be composed in either order. -/
theorem exchange {a z : B} {p q p' q' : a ⟶ P.obj} {t : p' ⟶ q'} {u v u' v' : P.obj ⟶ z}
    {s : u' ⟶ v'} (ht : P.IsRightLinear p q t) (hs : P.IsLeftLinear u v s) (hp : p' = p ≫ P.fn)
    (hq : q' = q ≫ P.fn) (hu : u' = P.fn ≫ u) (hv : v' = P.fn ≫ v) :
    (arr p * cell s) ++ (cell t * arr v) = (cell t * arr u) ++ (arr q * cell s) := by
  obtain ⟨s₀, h⟩ := hs.exists_eq hu
  have e : P.fn ≫ v' = P.sq ≫ v := by rw [hv, P.sq_eq, Strict.assoc]
  have h₁ (r : a ⟶ P.obj) : arr r * cell s = (arr (r ≫ P.fn) * cell s₀) ++
      ((arr r * cell P.mul) * arr v) := by
    rw [h, ← cell_whiskerLeft P.fn, ← cell_whiskerRight P.mul, arr_horiz_vert_of _ _ e,
      cell_whiskerLeft, cell_whiskerRight, ← horiz_assoc, ← horiz_assoc, arr_comp]
  have h₂ := horiz_vert t (𝟙 q') (𝟙 u) s₀
  have h₃ := horiz_vert (𝟙 p') t s₀ (𝟙 v')
  rw [cell_id, cell_id, vert_arr, arr_vert] at h₂ h₃
  have h₄ : (cell t * arr v') ++ ((arr q * cell P.mul) * arr v) =
      ((arr p * cell P.mul) * arr v) ++ (cell t * arr v) := by
    rw [hv, arr_comp, ← horiz_assoc, ← cell_whiskerRight t, ← cell_whiskerLeft q,
      ← vert_horiz_arr_of _ (by rw [hq, P.sq_eq, Strict.assoc]), cell_whiskerRight,
      cell_whiskerLeft, ht, ← cell_whiskerLeft p, vert_horiz_arr_of _ hp.symm]
  rw [h₁, h₁, vert_assoc, ← h₄, ← vert_assoc, ← vert_assoc, ← hp, ← hq, h₃, h₂]

/-- Identities are maps of free right modules. -/
theorem isRightLinear_id {a : B} {p p' : a ⟶ P.obj} (hp : p' = p ≫ P.fn) :
    P.IsRightLinear p p (𝟙 p') := by
  rw [isRightLinear_iff hp hp]
  simp

/-- A map of generators gives a map of free right modules. -/
theorem isRightLinear_whiskerRight {a : B} {p q : a ⟶ P.obj} (f : p ⟶ q) :
    P.IsRightLinear p q (f ▷ P.fn) := by
  have h₁ := horiz_vert f (𝟙 q) (𝟙 P.sq) P.mul
  have h₂ := horiz_vert (𝟙 p) f P.mul (𝟙 P.fn)
  rw [cell_id, cell_id, vert_arr, arr_vert] at h₁ h₂
  rw [IsRightLinear, cell_whiskerRight, horiz_assoc, ← arr_comp, ← P.sq_eq, h₁, h₂]

/-- Composition with a 1-morphism preserves maps of free right modules. -/
theorem IsRightLinear.whiskerLeft {a' a : B} {p q p' q' : a ⟶ P.obj} {t : p' ⟶ q'}
    (h : P.IsRightLinear p q t) (hp : p' = p ≫ P.fn) (hq : q' = q ≫ P.fn) (f : a' ⟶ a) :
    P.IsRightLinear (f ≫ p) (f ≫ q) (f ◁ t) := by
  have h₁ := arr_horiz_vert_of f (t ▷ P.fn) (by rw [hq, P.sq_eq, Strict.assoc]) (q ◁ P.mul)
  have h₂ := arr_horiz_vert_of f (p ◁ P.mul) hp.symm t
  rw [cell_whiskerRight, cell_whiskerLeft] at h₁
  rw [cell_whiskerLeft] at h₂
  rw [IsRightLinear, cell_whiskerLeft, arr_comp, arr_comp, horiz_assoc, horiz_assoc, horiz_assoc,
    ← h₁, ← h₂, h]

/-- Identities are maps of free left modules. -/
theorem isLeftLinear_id {z : B} {u u' : P.obj ⟶ z} (hu : u' = P.fn ≫ u) :
    P.IsLeftLinear u u (𝟙 u') := by
  rw [isLeftLinear_iff hu hu]
  simp

/-- A map of generators gives a map of free left modules. -/
theorem isLeftLinear_whiskerLeft {z : B} {u v : P.obj ⟶ z} (f : u ⟶ v) :
    P.IsLeftLinear u v (P.fn ◁ f) := by
  have h₁ := horiz_vert (𝟙 P.sq) P.mul f (𝟙 v)
  have h₂ := horiz_vert P.mul (𝟙 P.fn) (𝟙 u) f
  rw [cell_id, cell_id, vert_arr, arr_vert] at h₁ h₂
  rw [IsLeftLinear, cell_whiskerLeft, ← horiz_assoc, ← arr_comp, ← P.sq_eq, h₁, h₂]

/-- Composition with a 1-morphism preserves maps of free left modules. -/
theorem IsLeftLinear.whiskerRight {y z : B} {u v u' v' : P.obj ⟶ y} {s : u' ⟶ v'}
    (h : P.IsLeftLinear u v s) (hu : u' = P.fn ≫ u) (hv : v' = P.fn ≫ v) (g : y ⟶ z) :
    P.IsLeftLinear (u ≫ g) (v ≫ g) (s ▷ g) := by
  have h₁ := vert_horiz_arr_of (P.fn ◁ s) (by rw [hv, P.sq_eq, Strict.assoc]) (P.mul ▷ v) g
  have h₂ := vert_horiz_arr_of (P.mul ▷ u) hu.symm s g
  rw [cell_whiskerRight, cell_whiskerLeft] at h₁
  rw [cell_whiskerRight] at h₂
  rw [IsLeftLinear, cell_whiskerRight, arr_comp, arr_comp, ← horiz_assoc, ← horiz_assoc,
    ← horiz_assoc, ← h₁, ← h₂, h]

/-- The right action on a free right module, carried along an isomorphism. -/
def rightAction (Q : Splitting B) {x : B} {f g c : x ⟶ Q.obj} (hc : c = f ≫ Q.fn) (e : g ≅ c) :
    g ≫ Q.fn ⟶ g :=
  e.hom ▷ Q.fn ≫ eqToHom (by rw [hc, Q.sq_eq, Strict.assoc]) ≫ f ◁ Q.mul ≫ eqToHom hc.symm ≫ e.inv

/-- The left action on a free left module, carried along an isomorphism. -/
def leftAction (P : Splitting B) {y : B} {f g c : P.obj ⟶ y} (hc : c = P.fn ≫ f) (e : c ≅ g) :
    P.fn ≫ g ⟶ g :=
  P.fn ◁ e.inv ≫ eqToHom (by rw [hc, P.sq_eq, Strict.assoc]) ≫ P.mul ▷ f ≫ eqToHom hc.symm ≫ e.hom

/-- The cell of a right action. -/
theorem cell_rightAction {x : B} {f g c : x ⟶ Q.obj} (hc : c = f ≫ Q.fn) (e : g ≅ c) :
    cell (Q.rightAction hc e) =
      (cell e.hom * arr Q.fn) ++ ((arr f * cell Q.mul) ++ cell e.inv) := by
  rw [rightAction, cell_comp_casts, cell_whiskerLeft, cell_whiskerRight]

/-- The right action followed by the isomorphism. -/
theorem rightAction_hom {x : B} {f g c : x ⟶ Q.obj} (hc : c = f ≫ Q.fn) (e : g ≅ c) :
    cell (Q.rightAction hc e) ++ cell e.hom =
      (cell e.hom * arr Q.fn) ++ (arr f * cell Q.mul) := by
  rw [← cell_comp, rightAction]
  simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
  rw [cell_comp_eqToHom_comp, cell_comp_eqToHom, cell_whiskerLeft, cell_whiskerRight]

/-- The inverse isomorphism followed by the right action. -/
theorem inv_rightAction {x : B} {f g c : x ⟶ Q.obj} (hc : c = f ≫ Q.fn) (e : g ≅ c) :
    (cell e.inv * arr Q.fn) ++ cell (Q.rightAction hc e) =
      (arr f * cell Q.mul) ++ cell e.inv := by
  rw [← cell_whiskerRight, ← cell_comp, rightAction, inv_hom_whiskerRight_assoc,
    cell_eqToHom_comp, cell_comp_eqToHom_comp, cell_whiskerLeft]

/-- The left action followed by the isomorphism. -/
theorem leftAction_inv {y : B} {f g c : P.obj ⟶ y} (hc : c = P.fn ≫ f) (e : c ≅ g) :
    cell (P.leftAction hc e) ++ cell e.inv =
      (arr P.fn * cell e.inv) ++ (cell P.mul * arr f) := by
  rw [← cell_comp, leftAction]
  simp only [Category.assoc, e.hom_inv_id, Category.comp_id]
  rw [cell_comp_eqToHom_comp, cell_comp_eqToHom, cell_whiskerLeft, cell_whiskerRight]

/-- The isomorphism followed by the left action. -/
theorem hom_leftAction {y : B} {f g c : P.obj ⟶ y} (hc : c = P.fn ≫ f) (e : c ≅ g) :
    (arr P.fn * cell e.hom) ++ cell (P.leftAction hc e) =
      (cell P.mul * arr f) ++ cell e.hom := by
  rw [← cell_whiskerLeft, ← cell_comp, leftAction, whiskerLeft_hom_inv_assoc,
    cell_eqToHom_comp, cell_comp_eqToHom_comp, cell_whiskerRight]

end Splitting

end FurtherProofs.GrayCategories
