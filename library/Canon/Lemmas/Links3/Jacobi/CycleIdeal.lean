import Canon.Jacobi.Stack
import Canon.Jacobi.TreeDiagram
import Canon.Lemmas.Jacobi.Forest.AttachStar
import Canon.Lemmas.Jacobi.StackLaws

/-!
# The diagrams with a cycle span an ideal

For the stacking product of Jacobi diagrams on strands and with coloured legs, the combinations of
diagrams with a cycle form a two-sided ideal: the graph of a product is the disjoint union of the
graphs of the factors, and it has a cycle as soon as one of the two has one.
-/

noncomputable section

namespace Published3

open Jacobi Jacobi.TangleSpace

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- The product of a combination of diagrams with a cycle and a diagram is such a combination. -/
theorem stack_mem_cyclePart_of_left
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk) {x : TangleSpace k κ}
    (hx : x ∈ cyclePart k κ) (y : TangleSpace k κ) : stack k κ hκ x y ∈ cyclePart k κ := by
  refine (Submodule.span_le (p := (cyclePart k κ).comap ((stack k κ hκ).flip y))).mpr ?_ hx
  rintro _ ⟨D, hD, rfl⟩
  change stack k κ hκ (of k κ D) y ∈ cyclePart k κ
  induction y using TangleSpace.induction_on with
  | h0 => rw [map_zero]; exact zero_mem _
  | hof E =>
    rw [stack_of_of]
    exact Submodule.subset_span ⟨_, (Diagram.hasCycle_sum_iff D.graph E.graph).mpr (Or.inl hD), rfl⟩
  | hadd a b ha hb => rw [map_add]; exact add_mem ha hb
  | hsmul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- The product of a diagram and a combination of diagrams with a cycle is such a combination. -/
theorem stack_mem_cyclePart_of_right
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk) (x : TangleSpace k κ)
    {y : TangleSpace k κ} (hy : y ∈ cyclePart k κ) : stack k κ hκ x y ∈ cyclePart k κ := by
  refine (Submodule.span_le (p := (cyclePart k κ).comap (stack k κ hκ x))).mpr ?_ hy
  rintro _ ⟨E, hE, rfl⟩
  change stack k κ hκ x (of k κ E) ∈ cyclePart k κ
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | hof D =>
    rw [stack_of_of]
    exact Submodule.subset_span ⟨_, (Diagram.hasCycle_sum_iff D.graph E.graph).mpr (Or.inr hE), rfl⟩
  | hadd a b ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | hsmul r a ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha

end Published3

end
