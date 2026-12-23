/-
The boundary components as vertices of the tree of a torus decomposition.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Tree

/-!
# Boundary components in the tree of a torus decomposition

An arc from the base point to a boundary component of a cut manifold gives a vertex of the tree with
a leaf for every lifted boundary torus: the leaf if the component is a torus, and otherwise the
lifted piece that holds it.

## Main definitions

* `UniversalPairing.boundaryVertex`: the vertex.
-/

noncomputable section

open Set
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)

namespace UniversalPairing

variable {M : Type*} [TopologicalSpace M] {C : TwoSidedCut M} {x₀ x : M}

open Classical in
/-- **The vertex of a boundary component**, with an arc to a point of it. -/
def boundaryVertex (hx : x ∈ C.surfaceᶜ) (g : Path x₀ x) :
    Piece x₀ C.surfaceᶜ ⊕ Piece x₀ (torusBoundary M) :=
  if h : x ∈ torusBoundary M then .inr (.of h (qmk g)) else .inl (.of hx (qmk g))

theorem boundaryVertex_of_mem (hx : x ∈ C.surfaceᶜ) (h : x ∈ torusBoundary M) (g : Path x₀ x) :
    boundaryVertex hx g = .inr (.of h (qmk g)) :=
  dif_pos h

theorem boundaryVertex_of_notMem (hx : x ∈ C.surfaceᶜ) (h : x ∉ torusBoundary M) (g : Path x₀ x) :
    boundaryVertex hx g = .inl (.of hx (qmk g)) :=
  dif_neg h

/-- A path in the boundary that meets a boundary torus stays there. -/
theorem apply_mem_torusBoundary {S : Type*} [TopologicalSpace S] {f : C(S, M)}
    (hfb : range f = Canon.manifoldBoundary 3 M) {s t : S} (γ : Path s t)
    (h : f s ∈ torusBoundary M) (u : unitInterval) : f (γ u) ∈ torusBoundary M :=
  subset_torusBoundary (isPreconnected_range (f.continuous.comp γ.continuous))
    (hfb ▸ range_comp_subset_range _ _) ⟨f s, ⟨0, by simp⟩, h⟩ ⟨u, rfl⟩

end UniversalPairing
