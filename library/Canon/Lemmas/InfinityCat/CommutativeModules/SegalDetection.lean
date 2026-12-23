import Canon.Lemmas.InfinityCat.CommutativeModules.SegalLegs

/-!
# CoCartesian edges are detected on the points

In a symmetric monoidal infinity-category an edge is coCartesian as soon as, for every point of
its target, its composite with a coCartesian edge over the projection to that point is
coCartesian (Lurie, *Higher algebra*, proof of Lemma 3.4.3.3).

## Main results

* `InfinityCat.IsSymmetricMonoidal.isCoCartesianEdge_of_points`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

/-- **CoCartesian edges are detected on the points.** -/
theorem IsSymmetricMonoidal.isCoCartesianEdge_of_points {C : SSet.{u}} {q : C ⟶ NFin.{u}}
    [hq : IsSymmetricMonoidal q] {n : ℕ} {x a : C _⦋0⦌} (e₁ : Edge x a)
    (ha : q.app _ a = NFin.pt n)
    (h : ∀ i : Fin n, ∃ (s : C _⦋0⦌) (e₂ : Edge a s) (e₃ : Edge x s),
      IsCoCartesianEdge q e₂.edge ∧ IsCoCartesianEdge q e₃.edge ∧
        q.app _ e₂.edge = (NFin.rho n i).edge ∧ Nonempty (Edge.CompStruct e₁ e₂ e₃)) :
    IsCoCartesianEdge q e₁.edge := by
  have := hq.isCoCartesianFibration.1
  have : SSet.Quasicategory C := quasicategory_of_innerFibration q
  have key : ∀ {s : NFin.{u} _⦋0⦌}, q.app _ a = s → ∀ {t : Fin n → NFin.{u} _⦋0⦌}
      {φ : ∀ i, Edge s (t i)} {F : ∀ i, (fibre q s : SSet.{u}) ⟶ fibre q (t i)},
      (∀ i, IsAssociatedFunctor q (φ i) (F i)) → IsEquivalence (Pi.lift F) →
      (∀ i, ∃ (c : C _⦋0⦌) (g : Edge a c) (f : Edge x c), IsCoCartesianEdge q g.edge ∧
        q.app _ g.edge = (φ i).edge ∧ Nonempty (Edge.CompStruct e₁ g f) ∧
        IsCoCartesianEdge q f.edge) → IsCoCartesianEdge q e₁.edge := by
    rintro s rfl t φ F hF heq h'
    exact IsCoCartesianEdge.of_pi_lift hq.isCoCartesianFibration e₁ hF heq h'
  obtain ⟨F, hF, heq⟩ := hq.segal n
  exact key ha hF heq fun i ↦ by
    obtain ⟨s, e₂, e₃, h₂, h₃, hp, ht⟩ := h i
    exact ⟨s, e₂, e₃, h₂, hp, ht, h₃⟩

end InfinityCat
