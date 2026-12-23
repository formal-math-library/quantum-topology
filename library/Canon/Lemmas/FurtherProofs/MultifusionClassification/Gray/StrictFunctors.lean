/-
Strict functors of linear 2-categories and of linear Gray categories, and their equality.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Cells
import Canon.HigherFusion.FusionTwo.Classification.GrayCat

/-!
# Strict functors and their equality

Strict functors are equal as soon as they agree on 2-morphisms.

* `FurtherProofs.GrayCategories.mkTwoFun`: strict 2-functors from heterogeneous laws.
* `FurtherProofs.GrayCategories.twoFun_ext`: equality of strict 2-functors.
* `FurtherProofs.GrayCategories.functor_ext`: equality of strict functors of linear Gray
  categories.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι ι' : Type}

/-- A strict linear 2-functor from heterogeneous laws. -/
abbrev mkTwoFun {B C : LinearTwoCat.{w, u} k} (F : B → C) (map : ∀ x y, (x ⟶ y) ⥤ (F x ⟶ F y))
    (linear : ∀ x y, (map x y).Additive ∧ (map x y).Linear k)
    (map_id : ∀ x, (map x x).obj (𝟙 x) = 𝟙 (F x))
    (map_comp : ∀ {x y z} (p : x ⟶ y) (q : y ⟶ z),
      (map x z).obj (p ≫ q) = (map x y).obj p ≫ (map y z).obj q)
    (map_left : ∀ {x y z} (p : x ⟶ y) {q q' : y ⟶ z} (θ : q ⟶ q'),
      (map x z).map (p ◁ θ) ≍ (map x y).obj p ◁ (map y z).map θ)
    (map_right : ∀ {x y z} {p p' : x ⟶ y} (η : p ⟶ p') (q : y ⟶ z),
      (map x z).map (η ▷ q) ≍ (map x y).map η ▷ (map y z).obj q) : LinearTwoFun B C F where
  map := map
  linear := linear
  map_id := map_id
  map_comp := map_comp
  map_whiskerLeft p _ _ θ := (conj_eqToHom_iff_heq _ _ _ (map_comp _ _)).2 (map_left p θ)
  map_whiskerRight η q := (conj_eqToHom_iff_heq _ _ _ (map_comp _ _)).2 (map_right η q)

/-- Strict 2-functors with the same map of objects are equal if they agree on all 2-morphisms. -/
theorem twoFun_ext {B C : LinearTwoCat.{w, u} k} {F : B → C} {Φ Ψ : LinearTwoFun B C F}
    (h : ∀ {x y : B} {p q : x ⟶ y} (α : p ⟶ q),
      cell ((Φ.map x y).map α) = cell ((Ψ.map x y).map α)) : Φ = Ψ := by
  obtain ⟨m, h₁, h₂, h₃, h₄, h₅⟩ := Φ
  obtain ⟨m', h₁', h₂', h₃', h₄', h₅'⟩ := Ψ
  obtain rfl : m = m' := funext fun x => funext fun y =>
    eq_of_heq (heq_functor rfl rfl fun α => h α)
  rfl

/-- Strict functors are equal if they agree on all 2-morphisms. -/
theorem functor_ext {D : LinearGrayCat.{w, u} k ι} {E : LinearGrayCat.{w, u} k ι'} {f : ι → ι'}
    {Φ Ψ : LinearGrayCat.Functor D E f} (h : ∀ {i j : ι} {x y : D.hom i j} {p q : x ⟶ y}
      (α : p ⟶ q), cell (((Φ.fn i j).map x y).map α) = cell (((Ψ.fn i j).map x y).map α)) :
    Φ = Ψ := by
  obtain ⟨o, fn, h₁, h₂, h₃, h₄, h₅⟩ := Φ
  obtain ⟨o', fn', h₁', h₂', h₃', h₄', h₅'⟩ := Ψ
  obtain rfl : o = o' := funext fun i => funext fun j => funext fun x =>
    (cell_eq_iff.1 (h (𝟙 (𝟙 x)))).1
  obtain rfl : fn = fn' := funext fun i => funext fun j => twoFun_ext fun α => h α
  rfl

end FurtherProofs.GrayCategories
