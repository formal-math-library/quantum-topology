/-
Functors changed by an automorphism of one value.
-/
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.NatIso

/-!
# Functors changed by an automorphism of one value

A functor may be changed at one object by an automorphism of its value there. If this does not
commute with the values of the endomorphisms of the object, the functor is another one. So a
condition that allows the change does not determine the functor.

## Main definitions

* `FurtherNotions.conjugateAt`: the changed functor.

## Main results

* `FurtherNotions.conjugateAt_ne`: it differs from the original one.
-/

open CategoryTheory

noncomputable section

namespace FurtherNotions

variable {C D E : Type*} [Category C] [Category D] [Category E] (F : C ⥤ D) {X₀ : C}
  (z : F.obj X₀ ≅ F.obj X₀)

open scoped Classical in
/-- The automorphism `z` of the value at `X₀`, and the identity of the other values. -/
def automorphismAt (X : C) : F.obj X ≅ F.obj X :=
  Function.update (fun X => Iso.refl (F.obj X)) X₀ z X

/-- A property of `z` and of identities holds at every object. -/
theorem automorphismAt_induction {P : ∀ X, (F.obj X ≅ F.obj X) → Prop}
    (h : ∀ X, P X (Iso.refl (F.obj X))) (hz : P X₀ z) (X : C) : P X (automorphismAt F z X) := by
  classical
  by_cases hX : X = X₀
  · subst hX
    simpa [automorphismAt] using hz
  · simpa [automorphismAt, hX] using h X

/-- At the object itself it is `z`. -/
theorem automorphismAt_self : automorphismAt F z X₀ = z := by
  simp [automorphismAt]

/-- The functor `F` with its value at `X₀` read through `z`. -/
def conjugateAt : C ⥤ D :=
  F.copyObj F.obj (automorphismAt F z)

/-- Its values on morphisms. -/
theorem conjugateAt_map {X Y : C} (f : X ⟶ Y) : (conjugateAt F z).map f =
    (automorphismAt F z X).inv ≫ F.map f ≫ (automorphismAt F z Y).hom :=
  rfl

/-- A functor that makes `z` an identity does not see the change. -/
theorem map_conjugateAt_map (G : D ⥤ E) (h : G.map z.hom = 𝟙 _) {X Y : C} (f : X ⟶ Y) :
    G.map ((conjugateAt F z).map f) = G.map (F.map f) := by
  have h₁ := automorphismAt_induction F z (P := fun X i => G.map i.hom = 𝟙 (G.obj (F.obj X)))
    (fun _ => G.map_id _) h
  have h₂ : G.map (automorphismAt F z X).inv = 𝟙 (G.obj (F.obj X)) := by
    have h₃ := G.map_comp (automorphismAt F z X).hom (automorphismAt F z X).inv
    rwa [Iso.hom_inv_id, G.map_id, h₁, Category.id_comp, eq_comm] at h₃
  change G.map ((automorphismAt F z X).inv ≫ F.map f ≫ (automorphismAt F z Y).hom :
    F.obj X ⟶ F.obj Y) = G.map (F.map f)
  rw [G.map_comp, G.map_comp, h₁, h₂, Category.id_comp, Category.comp_id]

/-- The identity changes nothing. -/
theorem conjugateAt_refl (X₀ : C) : conjugateAt F (Iso.refl (F.obj X₀)) = F := by
  have h (X : C) : automorphismAt F (Iso.refl (F.obj X₀)) X = Iso.refl (F.obj X) :=
    automorphismAt_induction F (Iso.refl (F.obj X₀)) (P := fun X i => i = Iso.refl (F.obj X))
      (fun _ => rfl) rfl X
  refine Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  rw [conjugateAt_map, h, h]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- An endomorphism whose value does not commute with `z` tells the two functors apart. -/
theorem conjugateAt_ne {f : X₀ ⟶ X₀} (h : F.map f ≫ z.hom ≠ z.hom ≫ F.map f) :
    conjugateAt F z ≠ F := fun e => h (by
  have h1 : (conjugateAt F z).map f = F.map f :=
    (Functor.congr_hom e f).trans ((Category.id_comp _).trans (Category.comp_id _))
  rw [conjugateAt_map, automorphismAt_self] at h1
  exact (Iso.inv_comp_eq z).1 h1)

end FurtherNotions
