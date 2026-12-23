import Canon.Lemmas.Supplements.LeftActions.Values

/-!
# Left-tensored infinity-categories and coCartesian fibrations over `N(Δᵒᵖ) × Δ¹`

An infinity-category left tensored over a monoidal one is, in Lurie's *Higher algebra* (Variant
4.2.2.11), a coCartesian fibration over `N(Δᵒᵖ) × Δ¹` with Segal's conditions.  Such a fibration
amounts to a map between its parts over the two ends of `Δ¹`.

## Main results

* `InfinityCat.isLeftTensored_iff_exists_coCartesianFibration`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open Supplements

namespace InfinityCat

/-- Segal's condition at a pair of edges depends on the edges alone. -/
private theorem exists_isAssociatedFunctor_congr {E K : SSet.{u}} {P : E ⟶ K}
    {s t t' s₁ t₁ t₁' : K _⦋0⦌} {e : Edge s t} {e' : Edge s t'} {e₁ : Edge s₁ t₁} {e₁' : Edge s₁ t₁'}
    (h : e.edge = e₁.edge) (h' : e'.edge = e₁'.edge) :
    (∃ G H, IsAssociatedFunctor P e G ∧ IsAssociatedFunctor P e' H ∧ IsEquivalence (lift G H)) ↔
      ∃ G H, IsAssociatedFunctor P e₁ G ∧ IsAssociatedFunctor P e₁' H ∧
        IsEquivalence (lift G H) := by
  obtain rfl : s = s₁ := by rw [← e.src_eq, h, e₁.src_eq]
  obtain rfl : t = t₁ := by rw [← e.tgt_eq, h, e₁.tgt_eq]
  obtain rfl : t' = t₁' := by rw [← e'.tgt_eq, h', e₁'.tgt_eq]
  rw [Edge.ext h, Edge.ext h']

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- **A map `r : M ⟶ A` to an infinity-category over `N(Δᵒᵖ)` is left tensored exactly if it is an
isofibration and comes from a coCartesian fibration `P` over `N(Δᵒᵖ) × Δ¹` with Segal's conditions**:
the part of `P` over the end `1` is a monoidal infinity-category, and for every `n` transport from
`([n], 0)` to `([n], 1)` and, along the last vertex, to `([0], 0)` are jointly an equivalence.  That
`r` comes from `P` means that, up to equivalence over `N(Δᵒᵖ)`, it is the map that sends a
coCartesian edge of `P` over `{[n]} × Δ¹` to its target. -/
theorem isLeftTensored_iff_exists_coCartesianFibration :
    IsLeftTensored p r ↔ IsIsofibration r ∧
      ∃ (E : SSet.{u}) (P : E ⟶ NDelta.{u} 1 ⊗ Δ[1]), IsCoCartesianFibration P ∧
        IsAssociatedMap P p r ∧ IsDeltaMonoidal 1 (lastPart.proj P) ∧
        ∀ n : ℕ, ∃ G H,
          IsAssociatedFunctor P
            (LeftActions.cylinderEdge (Edge.id (NDelta.pt fun _ => ⦋n⦌)) zero_le_one) G ∧
          IsAssociatedFunctor P
            (LeftActions.cylinderEdge (NDelta.lastVertexEdge n) (le_refl 0)) H ∧
          IsEquivalence (lift G H) := by
  have key {E : SSet.{u}} (P : E ⟶ NDelta.{u} 1 ⊗ Δ[1]) (n : ℕ) :=
    exists_isAssociatedFunctor_congr (P := P) (LeftActions.edgeAt_edge (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
      (LeftActions.map_arrowEnd_edge (NDelta.lastVertexEdge n) 0)
  refine ⟨fun h => ⟨h.isIsofibration, ?_⟩, fun ⟨hr, _, P, hP, h, hT, hs⟩ =>
    (LeftActions.isLeftTensored_iff hP h hr).2 ⟨hT, fun n => (key P n).2 (hs n)⟩⟩
  obtain ⟨E, P, hP, hr⟩ := LeftActions.exists_isAssociatedMap h
  obtain ⟨hT, hs⟩ := (LeftActions.isLeftTensored_iff hP hr h.isIsofibration).1 h
  exact ⟨E, P, hP, hr, hT, fun n => (key P n).1 (hs n)⟩

end InfinityCat
