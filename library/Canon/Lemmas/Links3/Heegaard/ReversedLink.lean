/-
The Heegaard diagrams of the reversed link.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Manifold3.LinkDiagram

/-!
# Heegaard diagrams of the reversed link

A link leaves the lower handlebody where the reversed link comes back to it.  So the Heegaard
diagrams of the reversed link are those of the link with the two families of basepoints exchanged.

## Main result

* `Manifold3.isLinkDiagram_reverse_iff`
-/

open Set
open scoped Manifold

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {g k l : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M}
  {L L' : Knot.Link I M l}

/-- A diagram of a link is, with the two families of basepoints exchanged, a diagram of the link
that runs backwards. -/
private theorem IsLinkDiagram.backwards (h : IsLinkDiagram g k H₁ H₂ α β w z L)
    (hL : ∀ c t, L' c t = L c (-t)) (hc : L'.carrier = L.carrier) :
    IsLinkDiagram g k H₁ H₂ α β z w L' where
  isPointed := h.isPointed.symm
  crosses i := by
    obtain ⟨c, d, s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    refine ⟨d, c, -t, -s, ε, hε, by rw [hL, neg_neg, ht], by rw [hL, neg_neg, hs], fun u hu' => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu u hu'
    simp only [hL, neg_sub, neg_add, neg_neg, sub_neg_eq_add]
    rw [add_comm u t, add_comm u s, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact ⟨h4, h3, h2, h1⟩
  disjoint_basepoints := h.disjoint_basepoints.symm
  carrier_inter := by rw [hc, h.carrier_inter, union_comm]
  lower_arcs := hc ▸ h.lower_arcs
  upper_arcs := hc ▸ h.upper_arcs

/-- **Diagrams of the reversed link.** They are the diagrams of the link with the two families of
basepoints exchanged. -/
theorem isLinkDiagram_reverse_iff :
    IsLinkDiagram g k H₁ H₂ α β w z L.reverse ↔ IsLinkDiagram g k H₁ H₂ α β z w L :=
  ⟨fun h => h.backwards (fun c t => (congrArg (L c) (neg_neg t)).symm) L.carrier_reverse.symm,
    fun h => h.backwards (fun _ _ => rfl) L.carrier_reverse⟩

end Manifold3
