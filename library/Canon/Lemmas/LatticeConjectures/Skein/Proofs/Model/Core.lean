/-
The core of a thickened ribbon graph drawn in space.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Inverse
import Canon.Lemmas.LatticeConjectures.Skein.Model.ThickGraph

/-!
# The core of a thickened ribbon graph

The core is the part of the drawing at small distance from the surface, away from the corners
between neighbouring legs. It contains the graphs of states; the loops of plaquette curves run
outside it.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.core`: the core.

## Main results

* `LatticeConjectures.Skein.IsPositiveMap.isSpaceChart`: positive maps are charts of space.
* `LatticeConjectures.Skein.ThickGraph.isOpen_region`: the region is open.
-/

open CombinatorialMapB Set RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- A positive map on an open set is a chart of space into space with its standard
orientation. -/
theorem IsPositiveMap.isSpaceChart {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {N : Set (ℝ × ℝ × ℝ)}
    (hg : IsPositiveMap g N) (hN : IsOpen N) :
    IsSpaceChart (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) g N :=
  ⟨hN, hg.contDiffOn.contMDiffOn, hg.injOn,
    fun p hp => preservesAt_space_of_det3_pos (hg.det_pos p hp)⟩

/-- A positive map on an open set carries its open subsets to open sets. -/
theorem IsPositiveMap.isOpen_image {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {N N' : Set (ℝ × ℝ × ℝ)}
    (hg : IsPositiveMap g N) (hN : IsOpen N) (hN' : IsOpen N') (hsub : N' ⊆ N) :
    IsOpen (g '' N') :=
  ((hg.isSpaceChart hN).mono hN' hsub).inverse.1

/-- The chart domain of a vertex is open. -/
theorem isOpen_vertexDom : IsOpen vertexDom :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- The chart domain of an edge is open. -/
theorem isOpen_bandDom : IsOpen bandDom :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}

/-- The part of the core in the chart of a vertex. -/
def vertexCoreDom : Set (ℝ × ℝ × ℝ) :=
  Ioo (-(3 / 2)) (3 / 2) ×ˢ Ioo (-(1 / 2)) (5 / 4) ×ˢ Ioo (-(1 / 4)) (1 / 4)

/-- The part of the core in the chart of an edge. -/
def bandCoreDom : Set (ℝ × ℝ × ℝ) :=
  Ioo 0 1 ×ˢ Ioo (-(3 / 4)) (3 / 4) ×ˢ Ioo (-(1 / 4)) (1 / 4)

/-- The core of a vertex lies in its chart. -/
theorem vertexCoreDom_subset : vertexCoreDom ⊆ vertexDom :=
  prod_mono (Ioo_subset_Ioo (by norm_num) (by norm_num))
    (prod_mono (Ioo_subset_Ioo (by norm_num) (by norm_num))
      (Ioo_subset_Ioo (by norm_num) (by norm_num)))

/-- The core of an edge lies in its chart. -/
theorem bandCoreDom_subset : bandCoreDom ⊆ bandDom :=
  prod_mono Subset.rfl (prod_mono (Ioo_subset_Ioo (by norm_num) (by norm_num))
    (Ioo_subset_Ioo (by norm_num) (by norm_num)))

namespace ThickGraph

variable {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)

/-- The core of a drawing. -/
def core : Set (ℝ × ℝ × ℝ) :=
  (⋃ v, G.vertexMap v '' vertexCoreDom) ∪ ⋃ e, G.bandMap e '' bandCoreDom

/-- The core lies in the region. -/
theorem core_subset_region : G.core ⊆ G.region :=
  union_subset_union (iUnion_mono fun _ => image_mono vertexCoreDom_subset)
    (iUnion_mono fun _ => image_mono bandCoreDom_subset)

/-- A point of the core of a vertex chart. -/
theorem vertexMap_mem_core {v : V} {p : ℝ × ℝ × ℝ} (hp : p ∈ vertexCoreDom) :
    G.vertexMap v p ∈ G.core :=
  Or.inl (mem_iUnion.2 ⟨v, mem_image_of_mem _ hp⟩)

/-- A point of the core of a band chart. -/
theorem bandMap_mem_core {e : E} {q : ℝ × ℝ × ℝ} (hq : q ∈ bandCoreDom) :
    G.bandMap e q ∈ G.core :=
  Or.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ hq⟩)

/-- Two points of vertex bodies are equal only at one vertex with equal coordinates. -/
theorem vertexMap_inj {v w : V} {p q : ℝ × ℝ × ℝ} (hp : p ∈ vertexDom) (hq : q ∈ vertexDom)
    (h : G.vertexMap v p = G.vertexMap w q) : v = w ∧ p = q := by
  obtain rfl : v = w := by
    by_contra hne
    exact Set.disjoint_left.1 (G.vertexMap_disjoint hne) (mem_image_of_mem _ hp)
      (h ▸ mem_image_of_mem _ hq)
  exact ⟨rfl, (G.vertexMap_positive v).injOn hp hq h⟩

/-- Two points of edge bodies are equal only at one edge with equal coordinates. -/
theorem bandMap_inj {e e' : E} {p q : ℝ × ℝ × ℝ} (hp : p ∈ bandDom) (hq : q ∈ bandDom)
    (h : G.bandMap e p = G.bandMap e' q) : e = e' ∧ p = q := by
  obtain rfl : e = e' := by
    by_contra hne
    exact Set.disjoint_left.1 (G.bandMap_disjoint hne) (mem_image_of_mem _ hp)
      (h ▸ mem_image_of_mem _ hq)
  exact ⟨rfl, (G.bandMap_positive e).injOn hp hq h⟩

/-- The region is open. -/
theorem isOpen_region : IsOpen G.region :=
  (isOpen_iUnion fun v =>
      (G.vertexMap_positive v).isOpen_image isOpen_vertexDom isOpen_vertexDom Subset.rfl).union
    (isOpen_iUnion fun e =>
      (G.bandMap_positive e).isOpen_image isOpen_bandDom isOpen_bandDom Subset.rfl)

end ThickGraph

end LatticeConjectures.Skein
