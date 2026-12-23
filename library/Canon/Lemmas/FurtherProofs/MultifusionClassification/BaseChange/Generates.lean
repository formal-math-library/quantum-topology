/-
Strict 2-functors that are equivalences on the 1-morphisms between generating objects.
-/
import Canon.Lemmas.Bicategory.CoveredEquivalence
import Canon.Lemmas.ShortProofs.WeakEquivalence.Biessential

/-!
# Equivalences on generating objects

A strict linear 2-functor that is an equivalence on the categories of 1-morphisms between the
objects of a generating family is an equivalence on all categories of 1-morphisms.

* `FurtherProofs.MultifusionClassification.isEquivalence_map_of_generates`
-/

universe w u

open CategoryTheory Bicategory HigherFusion Limits ShortProofs.WeakEquivalence

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

/-- The 2-morphisms of a linear 2-category are added compatibly with whiskering. -/
theorem locallyPreadditive (B : LinearTwoCat.{w, u} k) : LocallyPreadditive B where
  whiskerLeft_add := LocallyLinear.whiskerLeft_add (k := k)
  add_whiskerRight := LocallyLinear.add_whiskerRight (k := k)

/-- A strict 2-functor that is an equivalence on the 1-morphisms between generating objects is one
on all 1-morphisms. -/
theorem isEquivalence_map_of_generates {B C : LinearTwoCat.{w, u} k} {f : B → C}
    (Φ : LinearTwoFun B C f) {α : Sort*} {p : α → B} (hp : B.Generates p)
    (hB : ∀ x y : B, HasFiniteBiproducts (x ⟶ y) ∧ IsIdempotentComplete (x ⟶ y))
    (h : ∀ a b, (Φ.map (p a) (p b)).IsEquivalence) (x y : B) : (Φ.map x y).IsEquivalence := by
  let F := toPseudofunctor Φ
  have (a b : B) : (F.mapFunctor a b).Additive := (Φ.linear a b).1
  have := locallyPreadditive B
  have := locallyPreadditive C
  have (x y : B) := (hB x y).1
  have (x y : B) := (hB x y).2
  have h' (b : α) : (F.mapFunctor x (p b)).IsEquivalence := by
    obtain ⟨n, a, _, _, _, _, hx⟩ := hp x
    have (i : Fin n) : (F.mapFunctor (p (a i)) (p b)).IsEquivalence := h (a i) b
    exact F.isEquivalence_mapFunctor_left hx
  obtain ⟨n, a, _, _, _, _, hy⟩ := hp y
  have (i : Fin n) := h' (a i)
  exact F.isEquivalence_mapFunctor_right hy

end FurtherProofs.MultifusionClassification
