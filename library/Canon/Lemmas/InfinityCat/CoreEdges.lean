import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Edges and the core of an infinity-category

A map lands in the core as soon as it sends every edge to an invertible edge, and a map out of the
core sends every edge to an invertible one.

## Main results

* `InfinityCat.range_le_core_of_edges`, `InfinityCat.isInvertibleEdge_app_core`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {L X S : SSet.{u}}

/-- A map lands in the core as soon as it sends every edge to an invertible edge. -/
theorem range_le_core_of_edges (φ : L ⟶ X)
    (h : ∀ ε : L _⦋1⦌, IsInvertibleEdge (Edge.mk' (φ.app _ ε))) :
    Subcomplex.range φ ≤ core X := by
  rintro Δ _ ⟨z, rfl⟩ e
  exact isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply φ e.op z) (h _)

/-- A map out of the core sends every edge to an invertible edge. -/
theorem isInvertibleEdge_app_core [Quasicategory S] (φ : X ⟶ S)
    (z : (core X : SSet.{u}) _⦋1⦌) : S.IsInvertibleEdge (φ.app _ z.1) := by
  have hz : IsInvertibleEdge (Edge.mk' z.1) := isInvertibleEdge_of_edge_eq
    (by change X.map (𝟙 _) z.1 = z.1; rw [Functor.map_id_apply]) (z.2 (𝟙 _))
  exact (isInvertibleEdge_iff_edge _).1 (hz.map φ)

end InfinityCat
