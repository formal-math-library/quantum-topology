/-
Heegaard diagrams of a reversed knot.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Manifold3.KnotDiagram

/-!
# Diagrams of the reversed knot

A doubly pointed diagram of a knot with its basepoints exchanged is one of the reversed knot.

## Main result

* `KnotFloer.SurgeryFormula.isKnotDiagram_reverse`: the basepoints exchanged.
-/

open Set

namespace KnotFloer.SurgeryFormula

/-- With the two families of basepoints exchanged a diagram of a knot is one of its reverse. -/
theorem isKnotDiagram_reverse {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M} {K : Knot.Link I M 1}
    (h : Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K) :
    Manifold3.IsKnotDiagram g k H₁ H₂ α β z w K.reverse where
  isPointed := h.isPointed.symm
  crosses i := by
    obtain ⟨s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    refine ⟨-t, -s, ε, hε, by simpa using ht, by simpa using hs, fun u hu' => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hu u hu'
    simp only [Knot.Link.reverse_apply, neg_sub, neg_add_rev, neg_neg]
    exact ⟨by simpa [sub_eq_add_neg, add_comm] using h₄,
      by simpa [sub_eq_add_neg, add_comm] using h₃,
      by simpa [sub_eq_add_neg, add_comm] using h₂,
      by simpa [sub_eq_add_neg, add_comm] using h₁⟩
  disjoint_basepoints := h.disjoint_basepoints.symm
  carrier_inter := by rw [Knot.Link.carrier_reverse, h.carrier_inter, union_comm]
  lower_arcs := by simpa only [Knot.Link.carrier_reverse] using h.lower_arcs
  upper_arcs := by simpa only [Knot.Link.carrier_reverse] using h.upper_arcs

end KnotFloer.SurgeryFormula
