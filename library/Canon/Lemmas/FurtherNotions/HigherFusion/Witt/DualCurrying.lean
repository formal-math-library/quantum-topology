import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.ArrowClasses
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Values

/-!
# 1-morphisms from a product and the dual of a factor

Let `y` be a right dual of `x` in a linear Gray category.  The 1-morphisms `a ⊗ x ⟶ d` are the
1-morphisms `a ⟶ d ⊗ y`: composition with the coevaluation and with the evaluation are fully
faithful functors between them.

## Main definitions

* `FurtherNotions.DualCurrying.curry coev a d`: 1-morphisms `a ⊗ x ⟶ d` as 1-morphisms `a ⟶ d ⊗ y`.
* `FurtherNotions.DualCurrying.uncurry ev a d`: the converse.

## Main results

* `FurtherNotions.DualCurrying.faithful_curry`, `FurtherNotions.DualCurrying.full_curry`: currying is fully
  faithful.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat
open FurtherProofs FurtherProofs.Cells FurtherProofs.GrayWords
open FurtherProofs.MultifusionClassification (arr arr_comp_eq arr_eqToHom_comp hcomp leftArr
  rightArr)

namespace FurtherNotions.DualCurrying

section

variable {B : Type*} [Bicategory B] {a b c : B}

/-- Whiskering with a 1-morphism isomorphic to an identity is faithful. -/
theorem eq_of_whiskerLeft {p : a ⟶ b} (h : a = b) (e : p ≅ eqToHom h) {f g : b ⟶ c}
    {η θ : f ⟶ g} (H : p ◁ η = p ◁ θ) : η = θ := by
  subst h
  replace e : p ≅ 𝟙 a := e
  have h₁ (η : f ⟶ g) : e.inv ▷ f ≫ p ◁ η = 𝟙 a ◁ η ≫ e.inv ▷ g := (whisker_exchange _ _).symm
  have h₂ : 𝟙 a ◁ η ≫ e.inv ▷ g = 𝟙 a ◁ θ ≫ e.inv ▷ g := by rw [← h₁, ← h₁, H]
  exact (whiskerLeft_iff η θ).1 ((cancel_mono _).1 h₂)

/-- Whiskering with a 1-morphism isomorphic to an identity is faithful. -/
theorem eq_of_whiskerRight {p : b ⟶ c} (h : b = c) (e : p ≅ eqToHom h) {f g : a ⟶ b}
    {η θ : f ⟶ g} (H : η ▷ p = θ ▷ p) : η = θ := by
  subst h
  replace e : p ≅ 𝟙 b := e
  have h₁ (η : f ⟶ g) : f ◁ e.inv ≫ η ▷ p = η ▷ 𝟙 b ≫ g ◁ e.inv := whisker_exchange _ _
  have h₂ : η ▷ 𝟙 b ≫ g ◁ e.inv = θ ▷ 𝟙 b ≫ g ◁ e.inv := by rw [← h₁, ← h₁, H]
  exact (whiskerRight_iff η θ).1 ((cancel_mono _).1 h₂)

end

/-- Faithful linear functors that are inverse to each other on isomorphism classes are full. -/
theorem full_of_faithful_inverse (k : Type w) [Field k] {A B : Type*} [Category A] [Category B]
    [Preadditive A] [Linear k A] [Preadditive B] [Linear k B] (hA : Linear.HomFinite k A)
    (hB : Linear.HomFinite k B) (F : A ⥤ B) (G : B ⥤ A) [F.Additive] [F.Linear k] [G.Additive]
    [G.Linear k] [F.Faithful] [G.Faithful] (e : ∀ a, Nonempty (G.obj (F.obj a) ≅ a)) : F.Full where
  map_surjective {a b} := by
    have := hA.finiteDimensional_hom
    have := hB.finiteDimensional_hom
    have h₁ : Function.Injective (F.mapLinearMap k : (a ⟶ b) →ₗ[k] _) := F.map_injective
    have h₂ : Function.Injective (G.mapLinearMap k : (F.obj a ⟶ F.obj b) →ₗ[k] _) :=
      G.map_injective
    have h₃ := LinearMap.finrank_le_finrank_of_injective h₁
    have h₄ := LinearMap.finrank_le_finrank_of_injective h₂
    have h₅ := (Linear.homCongr k (e a).some (e b).some).finrank_eq
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 h₁

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l : ι}
  {x : D.hom j l} {y : D.hom l j} (ev : D.tensor y x ⟶ D.unit l) (coev : D.unit j ⟶ D.tensor x y)
  (a : D.hom i j) (d : D.hom i l)

/-- 1-morphisms from a product with `x` as 1-morphisms to a product with its dual. -/
def curry : (D.tensor a x ⟶ d) ⥤ (a ⟶ D.tensor d y) :=
  (D.right y).map _ _ ⋙ precomp _ (eqToHom (D.tensor_unit a).symm ≫
    ((D.left a).map _ _).obj coev ≫ eqToHom (D.tensor_assoc a x y).symm)

/-- 1-morphisms to a product with the dual of `x` as 1-morphisms from a product with `x`. -/
def uncurry : (a ⟶ D.tensor d y) ⥤ (D.tensor a x ⟶ d) :=
  (D.right x).map _ _ ⋙ postcomp _ (eqToHom (D.tensor_assoc d y x) ≫
    ((D.left d).map _ _).obj ev ≫ eqToHom (D.tensor_unit d))

theorem cell_curry {f g : D.tensor a x ⟶ d} (η : f ⟶ g) : cell ((curry coev a d).map η) =
    left (((D.left a).map _ _).obj coev) (tensorRight D y (cell η)) := by
  refine (left_cell _ _).symm.trans ?_
  rw [left_eqToHom_comp, left_comp_eqToHom]
  rfl

theorem cell_uncurry {f g : a ⟶ D.tensor d y} (η : f ⟶ g) : cell ((uncurry ev a d).map η) =
    right (((D.left d).map _ _).obj ev) (tensorRight D x (cell η)) := by
  refine (right_cell _ _).symm.trans ?_
  rw [right_eqToHom_comp, right_comp_eqToHom]
  rfl

theorem arr_curry (f : D.tensor a x ⟶ d) : arr ((curry coev a d).obj f) =
    hcomp (leftArr D a (arr coev)) (rightArr D y (arr f)) := by
  change arr ((_ ≫ _ ≫ _) ≫ _) = _
  rw [Bicategory.Strict.assoc, arr_eqToHom_comp, Bicategory.Strict.assoc, arr_comp_eq,
    arr_eqToHom_comp]
  rfl

open ArrowClasses (cls cls_comp cls_eqToHom map_cls cls_eq_iff)

theorem cls_curry (f : D.tensor a x ⟶ d) : cls ((curry coev a d).obj f) =
    ArrowClasses.tensorLeft D a (cls coev) * ArrowClasses.tensorRight D y (cls f) := by
  refine (cls_comp _ _).trans ?_
  simp only [cls_comp, cls_eqToHom, one_mul, mul_one]
  rfl

theorem cls_uncurry (f : a ⟶ D.tensor d y) : cls ((uncurry ev a d).obj f) =
    ArrowClasses.tensorRight D x (cls f) * ArrowClasses.tensorLeft D d (cls ev) := by
  refine (cls_comp _ _).trans ?_
  simp only [cls_comp, cls_eqToHom, one_mul, mul_one]
  rfl

variable {ev coev a d} (h : ArrowClasses.IsDual ev coev)
include h

/-- A 1-morphism is regained from its curried form. -/
theorem nonempty_uncurry_curry (f : D.tensor a x ⟶ d) :
    Nonempty ((uncurry ev a d).obj ((curry coev a d).obj f) ≅ f) := by
  rw [← cls_eq_iff, cls_uncurry, cls_curry, map_mul, mul_assoc, ← ArrowClasses.tensorRight_tensor,
    ArrowClasses.interchange, ← mul_assoc, ArrowClasses.tensorLeft_tensor,
    ← ArrowClasses.tensorLeft_tensorRight, ← map_mul, h.1, map_one, one_mul,
    ArrowClasses.tensorRight_unit]

/-- A 1-morphism is regained from its uncurried form. -/
theorem nonempty_curry_uncurry (f : a ⟶ D.tensor d y) :
    Nonempty ((curry coev a d).obj ((uncurry ev a d).obj f) ≅ f) := by
  rw [← cls_eq_iff, cls_curry, cls_uncurry, map_mul, ← mul_assoc, ← ArrowClasses.tensorRight_tensor,
    ← ArrowClasses.interchange, mul_assoc, ArrowClasses.tensorLeft_tensor,
    ← ArrowClasses.tensorLeft_tensorRight, ← map_mul, h.2, map_one, mul_one,
    ArrowClasses.tensorRight_unit]

/-- Currying is faithful. -/
theorem faithful_curry : (curry coev a d).Faithful := by
  refine ⟨fun {f g η θ} H => ?_⟩
  let P := ((D.right x).map _ _).obj (((D.left a).map _ _).obj coev)
  let Q := ((D.left (D.tensor a x)).map _ _).obj ev
  have h₁ (η : f ⟶ g) : right (((D.left d).map _ _).obj ev) (tensorRight D x
      (cell ((curry coev a d).map η))) * left P (cross D g ev) =
        left P (cross D f ev) * left P (left Q (cell η)) := by
    have e : tensorRight D x (left (((D.left a).map _ _).obj coev) (tensorRight D y (cell η))) =
        left P (tensorRight D (D.tensor y x) (cell η)) := by
      rw [tensorRight_tensor]
      exact mapFun_left_of_eq (D.right x) (D.tensor_assoc a x y) _ (((D.right y).map _ _).map η)
    rw [cell_curry, e, ← left_right_apply, ← map_mul, cross_natural_left, map_mul]
    congr 3
    exact tensorRight_unit D _
  have h₂ : left P (left Q (cell η)) = left P (left Q (cell θ)) := by
    have h₃ : left P (cross D f ev) * left P (left Q (cell η)) =
        left P (cross D f ev) * left P (left Q (cell θ)) := by rw [← h₁, ← h₁, H]
    have h₄ := congrArg (left P (crossInv D f ev) * ·) h₃
    simpa only [← mul_assoc, ← map_mul, crossInv_mul_cross, map_one, one_mul] using h₄
  let r : D.tensor (D.tensor a (D.unit j)) x ⟶ D.tensor a x :=
    P ≫ eqToHom (by rw [← D.tensor_assoc a x y, D.tensor_assoc (D.tensor a x)]) ≫ Q ≫
      eqToHom (D.tensor_unit _)
  have hr : Nonempty (r ≅ eqToHom (by rw [D.tensor_unit])) := by
    rw [← cls_eq_iff, cls_eqToHom]
    have := congrArg (ArrowClasses.tensorLeft D a) h.1
    simp only [r, P, Q, cls_comp, cls_eqToHom, one_mul, mul_one, ← map_cls]
    rw [map_mul, map_one, ArrowClasses.tensorLeft_tensorRight] at this
    rw [← this, ArrowClasses.tensorLeft_tensor]
  refine eq_of_whiskerLeft _ hr.some (cell_injective ?_)
  rw [← left_cell, ← left_cell]
  simpa only [r, left_comp_apply, left_eqToHom_comp, left_comp_eqToHom] using h₂

/-- Uncurrying is faithful. -/
theorem faithful_uncurry : (uncurry ev a d).Faithful := by
  refine ⟨fun {f g η θ} H => ?_⟩
  let P := ((D.right y).map _ _).obj (((D.left d).map _ _).obj ev)
  let Q := ((D.left (D.tensor d y)).map _ _).obj coev
  have h₁ (η : f ⟶ g) : left (((D.left a).map _ _).obj coev) (tensorRight D y
      (cell ((uncurry ev a d).map η))) * right P (crossInv D g coev) =
        right P (crossInv D f coev) * right P (right Q (cell η)) := by
    have e : tensorRight D y (right (((D.left d).map _ _).obj ev) (tensorRight D x (cell η))) =
        right P (tensorRight D (D.tensor x y) (cell η)) := by
      rw [tensorRight_tensor]
      exact mapFun_right_of_eq (D.right y) (D.tensor_assoc d y x) _ (((D.right x).map _ _).map η)
    rw [cell_uncurry, e, left_right_apply, ← map_mul, crossInv_natural_left, map_mul]
    congr 3
    exact tensorRight_unit D _
  have h₂ : right P (right Q (cell η)) = right P (right Q (cell θ)) := by
    have h₃ : right P (crossInv D f coev) * right P (right Q (cell η)) =
        right P (crossInv D f coev) * right P (right Q (cell θ)) := by rw [← h₁, ← h₁, H]
    have h₄ := congrArg (right P (cross D f coev) * ·) h₃
    simpa only [← mul_assoc, ← map_mul, cross_mul_crossInv, map_one, one_mul] using h₄
  let r : D.tensor d y ⟶ D.tensor (D.tensor d (D.unit l)) y :=
    eqToHom (D.tensor_unit _).symm ≫ Q ≫
      eqToHom (by rw [← D.tensor_assoc d y x, D.tensor_assoc (D.tensor d y)]) ≫ P
  have hr : Nonempty (r ≅ eqToHom (by rw [D.tensor_unit])) := by
    rw [← cls_eq_iff, cls_eqToHom]
    have := congrArg (ArrowClasses.tensorLeft D d) h.2
    simp only [r, P, Q, cls_comp, cls_eqToHom, one_mul, ← map_cls]
    rw [map_mul, map_one, ArrowClasses.tensorLeft_tensorRight] at this
    rw [← this, ArrowClasses.tensorLeft_tensor]
  refine eq_of_whiskerRight _ hr.some (cell_injective ?_)
  rw [← right_cell, ← right_cell]
  simpa only [r, right_comp_apply, right_eqToHom_comp, right_eqToHom_cell] using h₂

/-- Currying is full. -/
theorem full_curry : (curry coev a d).Full := by
  have := faithful_curry (a := a) (d := d) h
  have := faithful_uncurry (a := a) (d := d) h
  obtain ⟨_, _⟩ := (D.right y).linear (D.tensor a x) d
  obtain ⟨_, _⟩ := (D.right x).linear a (D.tensor d y)
  have (p : a ⟶ D.tensor (D.tensor a x) y) : (precomp (D.tensor d y) p).Additive :=
    ⟨fun {_ _ _ _} => LocallyLinear.whiskerLeft_add (k := k) _ _ _⟩
  have (p : a ⟶ D.tensor (D.tensor a x) y) : (precomp (D.tensor d y) p).Linear k :=
    ⟨fun _ _ => LocallyLinear.whiskerLeft_smul (k := k) _ _ _⟩
  have (p : D.tensor (D.tensor d y) x ⟶ d) : (postcomp (D.tensor a x) p).Additive :=
    ⟨fun {_ _ _ _} => LocallyLinear.add_whiskerRight (k := k) _ _ _⟩
  have (p : D.tensor (D.tensor d y) x ⟶ d) : (postcomp (D.tensor a x) p).Linear k :=
    ⟨fun _ _ => LocallyLinear.smul_whiskerRight (k := k) _ _ _⟩
  have : (curry coev a d).Additive := inferInstanceAs (_ ⋙ precomp _ _).Additive
  have : (curry coev a d).Linear k := inferInstanceAs ((_ ⋙ precomp _ _).Linear k)
  have : (uncurry ev a d).Additive := inferInstanceAs (_ ⋙ postcomp _ _).Additive
  have : (uncurry ev a d).Linear k := inferInstanceAs ((_ ⋙ postcomp _ _).Linear k)
  exact full_of_faithful_inverse k (LocallyLinear.homFinite _ _) (LocallyLinear.homFinite _ _)
    (curry coev a d) (uncurry ev a d) (nonempty_uncurry_curry h)

end FurtherNotions.DualCurrying
