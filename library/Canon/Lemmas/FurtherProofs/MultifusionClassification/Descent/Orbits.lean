import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Mathlib.CategoryTheory.Quotient

/-!
# The orbits of an involution of the identity functor

## Main definitions

* `FurtherProofs.MultifusionClassification.Orbits τ`: the category whose morphisms are the orbits
  of morphisms under an involution `τ` of the identity functor.
-/

universe v u v' u'

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {P : Type u} [Category.{v} P] (τ : IdInvolution P)

/-- Two morphisms in one orbit. -/
def orbitRel : HomRel P := fun _ q f g => f = g ∨ f = g ≫ τ.app q

instance : Congruence (orbitRel τ) where
  equivalence :=
    { refl := fun _ => .inl rfl
      symm := fun {f g} h => h.imp Eq.symm fun h => by rw [h, Category.assoc, τ.square,
        Category.comp_id]
      trans := fun {f g e} h h' => by
        obtain rfl | rfl := h
        · exact h'
        · obtain rfl | rfl := h'
          · exact .inr rfl
          · exact .inl (by rw [Category.assoc, τ.square, Category.comp_id]) }
  comp_left f _ _ h := h.imp (congrArg (f ≫ ·)) fun h => by rw [h, Category.assoc]
  comp_right g h := h.imp (congrArg (· ≫ g)) fun h => by
    rw [h, Category.assoc, Category.assoc, τ.naturality]

/-- The category whose morphisms are the orbits of morphisms. -/
abbrev Orbits := CategoryTheory.Quotient (orbitRel τ)

namespace Orbits

/-- The functor to the orbits. -/
abbrev proj : P ⥤ Orbits τ := CategoryTheory.Quotient.functor (orbitRel τ)

theorem proj_map_eq_iff {p q : P} (f g : p ⟶ q) :
    (proj τ).map f = (proj τ).map g ↔ f = g ∨ f = g ≫ τ.app q :=
  CategoryTheory.Quotient.functor_map_eq_iff (orbitRel τ) f g

theorem proj_map_app (p : P) : (proj τ).map (τ.app p) = 𝟙 ((proj τ).obj p) :=
  ((proj_map_eq_iff τ _ _).2 (.inr (Category.id_comp _).symm)).trans ((proj τ).map_id p)

variable {τ} {C : Type u'} [Category.{v'} C]

/-- A functor on which the involution acts trivially, on the orbits. -/
abbrev lift (F : P ⥤ C) (h : ∀ p, F.map (τ.app p) = 𝟙 (F.obj p)) : Orbits τ ⥤ C :=
  CategoryTheory.Quotient.lift (orbitRel τ) F fun _ q f g e => by
    obtain rfl | rfl := e
    · rfl
    · rw [F.map_comp, h, Category.comp_id]

end Orbits

end FurtherProofs.MultifusionClassification
