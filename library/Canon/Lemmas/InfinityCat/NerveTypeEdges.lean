import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Edges of the nerve of the category of types

Two maps of types that give the same edge of the nerve of the category of types have the same
source and the same target, and agree up to these identifications.

* `InfinityCat.cast_apply_of_mk₁_eq`: this statement.
-/

universe u

open CategoryTheory

namespace InfinityCat

/-- Transporting an element along an identification of types and back gives the element. -/
theorem cast_cast_self {α β : Sort u} (h : α = β) (h' : β = α) (c : β) :
    cast h (cast h' c) = c := by
  subst h
  rfl

/-- Two maps of types whose edges of the nerve of the category of types are equal have the
same source and the same target, and agree up to these identifications. -/
theorem cast_apply_of_mk₁_eq {A B A' B' : Type u} {f : A ⟶ B} {g : A' ⟶ B'}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) :
    ∃ (hA : A = A') (hB : B = B'), ∀ x : A, cast hB (f x) = g (cast hA x) := by
  obtain ⟨rfl, rfl, h⟩ := (mk₁_eq_mk₁_iff f g).1 h
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [h]
  rfl

end InfinityCat
