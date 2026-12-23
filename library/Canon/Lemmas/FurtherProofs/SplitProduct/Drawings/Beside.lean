/-
Drawn links drawn as two others side by side.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra

/-!
# Drawn links side by side

A drawn link `Z` drawn as `X` and `Y` side by side: its link is the union of theirs, which may lie
anywhere, and its diagram is theirs side by side, placed as they are. A split union is one.

* `FurtherProofs.SplitProduct.IsBeside`: the relation.
* `FurtherProofs.SplitProduct.IsBeside.support_eq`: the points of the diagram are theirs.
-/

open GlFoam FoamCat Set

namespace FurtherProofs.SplitProduct

/-- `Z` is drawn as `X` and `Y` side by side. -/
structure IsBeside (X Y Z : DrawnLink) : Prop where
  carrier_eq : Z.link.carrier = X.link.carrier ∪ Y.link.carrier
  sideBySide : IsSideBySide X.diagram Y.diagram Z.diagram
  chart_left : EqOn Z.chart X.chart (diagramSupport X.diagram)
  chart_right : EqOn Z.chart Y.chart (diagramSupport Y.diagram)

theorem isBeside_of_isSplitUnion {X Y Z : DrawnLink} (h : IsSplitUnion X Y Z) :
    IsBeside X Y Z :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The points of a diagram made of two side by side are theirs. -/
theorem diagramSupport_of_isSideBySide {D D' D'' : DrawnDiagram} (h : IsSideBySide D D' D'') :
    diagramSupport D'' = diagramSupport D ∪ diagramSupport D' := by
  obtain ⟨f, hf, -⟩ := h.2.2.2
  apply subset_antisymm
  · refine iUnion_subset fun e => ?_
    obtain ⟨x, rfl⟩ := f.surjective e
    obtain ⟨h1, h2⟩ := hf x
    rw [h1, h2]
    cases x with
    | inl e =>
      exact subset_union_of_subset_left
        (subset_iUnion (fun e => segment ℝ (D.tail e) (D.head e)) e) _
    | inr e =>
      exact subset_union_of_subset_right
        (subset_iUnion (fun e => segment ℝ (D'.tail e) (D'.head e)) e) _
  · refine union_subset (iUnion_subset fun e => ?_) (iUnion_subset fun e => ?_)
    · refine subset_iUnion_of_subset (f (.inl e)) ?_
      rw [(hf (.inl e)).1, (hf (.inl e)).2]
      rfl
    · refine subset_iUnion_of_subset (f (.inr e)) ?_
      rw [(hf (.inr e)).1, (hf (.inr e)).2]
      rfl

/-- A segment that starts in an open half plane of the diagrams ends there. -/
theorem support_subset_of_tail {D : DrawnDiagram} {H : Set (ℝ × ℝ)} (hH : Convex ℝ H)
    (hD : ∀ e, D.tail e ∈ H) : diagramSupport D ⊆ H := by
  refine iUnion_subset fun e => hH.segment_subset (hD e) ?_
  obtain ⟨e', he', -⟩ := D.existsUnique_next e
  exact he' ▸ hD e'

/-- The diagram on the left is left of the axis. -/
theorem IsBeside.fst_neg {X Y Z : DrawnLink} (h : IsBeside X Y Z) {p : ℝ × ℝ}
    (hp : p ∈ diagramSupport X.diagram) : p.1 < 0 :=
  support_subset_of_tail (H := {p | p.1 < 0}) (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0)
    h.sideBySide.1 hp

/-- The diagram on the right is right of the axis. -/
theorem IsBeside.fst_pos {X Y Z : DrawnLink} (h : IsBeside X Y Z) {p : ℝ × ℝ}
    (hp : p ∈ diagramSupport Y.diagram) : 0 < p.1 :=
  support_subset_of_tail (H := {p | 0 < p.1}) (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0)
    h.sideBySide.2.1 hp

end FurtherProofs.SplitProduct
