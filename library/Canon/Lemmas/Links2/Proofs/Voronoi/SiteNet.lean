import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Net
import Canon.Published2.Voronoi.Basic
import Mathlib.Topology.Separation.Connected

/-!
# Cells of a net of sites

A net of sites `Canon.SurfaceCells.SiteNet` on a surface has cells of nearest site that stop at
distance two from the site. They are the restricted Voronoi cells on the part of the surface within
distance two of the sites, and their corners are its Voronoi vertices. Two cells have two common
points exactly when their sites are joined in the Delaunay graph, if one of the sites is near the
core of the surface. Elsewhere nothing is asked of the surface, and the graphs may differ.

## Main results

* `Published2.Links.SiteNet.cell_eq`
* `Published2.Links.SiteNet.isCorner_iff`
* `Published2.Links.SiteNet.adj_iff`, `Published2.Links.SiteNet.exists_not_adj`
-/

open Set Published2.Voronoi Canon.SurfaceCells

namespace Published2.Links.SiteNet

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (N : SiteNet V) {i j : Fin N.n}

/-- The part of the surface of a net within distance two of its sites. -/
def nearSites : Set V := {x ∈ N.S | ∃ i, ‖x - N.site i‖ ≤ 2}

/-- Different sites of a net are different points. -/
theorem site_injective : Function.Injective N.site := fun i j h => by
  by_contra hij
  have := N.sep i j hij
  rw [h, sub_self, norm_zero] at this
  linarith

/-- The cells of a net are the restricted Voronoi cells of its sites on the part of the surface
within distance two of the sites. -/
theorem cell_eq (i : Fin N.n) :
    N.cell i = restrictedCell (nearSites N) (range N.site) (N.site i) := by
  ext x
  simp only [SiteNet.cell, restrictedCell, nearSites, cell, mem_inter_iff, mem_ofPred_eq,
    forall_mem_range, dist_eq_norm]
  exact ⟨fun h => ⟨⟨h.1, i, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2.elim fun k hk =>
    (h.2 k).trans hk, h.2⟩⟩

/-- The corners of the cells of a net are the Voronoi vertices. -/
theorem isCorner_iff {p : V} : N.IsCorner p ↔ IsVertex (nearSites N) (range N.site) p := by
  simp only [SiteNet.IsCorner, IsVertex, exists_range_iff, cell_eq, (site_injective N).ne_iff]

/-- If the site `i` is near the core, its cell has two common points with the cell of `j` exactly
when the two sites are joined in the Delaunay graph. -/
theorem adj_iff (hi : N.Deep i) : N.Adj i j ↔
    (delaunayGraph (nearSites N) (range N.site)).Adj ⟨N.site i, i, rfl⟩ ⟨N.site j, j, rfl⟩ := by
  have he : ∀ k l, (⟨N.site k, k, rfl⟩ : range N.site) = ⟨N.site l, l, rfl⟩ ↔ k = l :=
    fun k l => Subtype.ext_iff.trans (site_injective N).eq_iff
  have hd : (delaunayGraph (nearSites N) (range N.site)).Adj ⟨N.site i, i, rfl⟩ ⟨N.site j, j, rfl⟩ ↔
      i ≠ j ∧ ∃ x ∈ N.cell i ∩ N.cell j, ∀ k, x ∈ N.cell k → k = i ∨ k = j := by
    simp only [delaunayGraph, ← cell_eq]
    refine and_congr (not_congr (he i j)) (exists_congr fun x => and_congr_right fun _ =>
      ⟨fun h k hk => (h ⟨N.site k, k, rfl⟩ (by rwa [← cell_eq])).imp (he k i).1 (he k j).1, ?_⟩)
    rintro h ⟨_, k, rfl⟩ hk
    exact (h k (by rwa [cell_eq])).imp (he k i).2 (he k j).2
  rw [hd]
  constructor
  · intro h
    obtain ⟨p, q, -, hpq⟩ := hi.exists_two_corners h
    obtain ⟨x, hx, hxc⟩ : ∃ x ∈ N.cell i ∩ N.cell j, ¬ N.IsCorner x := by
      by_contra! hall
      refine (hi.isPreconnected_inter h.1.symm).infinite_of_nontrivial ?_ ?_
      · obtain ⟨x, hx, y, hy, hxy⟩ := h.2
        exact ⟨x, hx, y, hy, hxy⟩
      · exact (toFinite {p, q}).subset fun x hx => hpq.le ⟨hx, hall x hx⟩
    refine ⟨h.1, x, hx, fun k hk => ?_⟩
    by_contra! hne
    exact hxc ⟨i, j, k, h.1, hne.1.symm, hne.2.symm, hx.1, hx.2, hk⟩
  · rintro ⟨hij, x, hx, hk⟩
    refine hi.adj_of_not_isCorner hij.symm hx ?_
    rintro ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
    rcases hk a ha with rfl | rfl <;> rcases hk b hb with rfl | rfl <;>
      rcases hk c hc with rfl | rfl <;> simp_all

/-- Away from the core the graphs may differ: the segment of three points with its two ends as
sites has two cells that meet in a single point. -/
theorem exists_not_adj : ∃ (N : SiteNet ℂ) (i j : Fin N.n), ¬ N.Adj i j ∧
    (delaunayGraph (nearSites N) (range N.site)).Adj ⟨N.site i, i, rfl⟩ ⟨N.site j, j, rfl⟩ := by
  let N : SiteNet ℂ :=
    { S := {0, 1, 2}
      K := ∅
      n := 2
      site := ![0, 2]
      isCompact_S := (toFinite _).isCompact
      site_mem := by simp [Fin.forall_fin_two]
      sep := by simp [Fin.forall_fin_two]
      cover := fun _ _ h => by simp at h
      frame := fun _ => .id
      flat := fun _ _ h => by simp at h
      onto := fun _ _ h => by simp at h }
  have h1 : ‖(1 : ℂ) - 2‖ = 1 := by norm_num
  have h0 : (1 : ℂ) ∈ N.cell 0 ∩ N.cell 1 := by
    simp [N, SiteNet.cell, Fin.forall_fin_two, h1]
  refine ⟨N, 0, 1, ?_, ⟨?_, 1, by rwa [← cell_eq, ← cell_eq], ?_⟩⟩
  · have h : ∀ x ∈ N.cell 0 ∩ N.cell 1, x = 1 := by
      rintro x ⟨⟨hx, -, h⟩, -, -, h'⟩
      have e := le_antisymm (h 1) (h' 0)
      rcases hx with rfl | rfl | rfl <;> simp_all [N]
    rintro ⟨-, x, hx, y, hy, hxy⟩
    exact hxy ((h x hx).trans (h y hy).symm)
  · simp [N, Subtype.ext_iff]
  · rintro ⟨_, k, rfl⟩ -
    fin_cases k <;> simp

end Published2.Links.SiteNet
