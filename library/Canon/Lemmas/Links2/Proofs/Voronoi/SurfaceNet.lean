/-
The cells of a net of sites on a surface are restricted Voronoi cells.
-/
import Canon.Lemmas.Port.Manifold.SurfaceCells.Net
import Canon.Published2.Voronoi.Basic
import Mathlib.Topology.Separation.Connected

/-!
# The cells of a net on a surface

The proofs cut a surface in a Euclidean space into the cells of a net of sites, which need to cover
the surface only near a compact core.  So a cell is cut off there at distance two from its site,
which the official restricted Voronoi cells are not.  The cells of the sites near the core lie on
the covered part of the surface, and are the restricted Voronoi cells of this part.  Two of them
have a side in common, in the proofs two different points, exactly if they are joined in the
official Delaunay graph, that is if they have a point in common that lies in no third cell.

## Main results

* `Published2.Links.Voronoi.cell_eq_inter_closedBall`: the cells of all sites.
* `Published2.Links.Voronoi.cell_eq`, `Published2.Links.Voronoi.adj_iff`: the cells of the sites
  near the core and their sides.
* `Published2.Links.Voronoi.cell_eq_of_subset`, `Published2.Links.Voronoi.adj_iff_of_subset`: the
  same when the core is the whole surface.
-/

namespace Published2.Links.Voronoi

open Port.SurfaceCells Published2.Voronoi Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (N : SiteNet V)
  {i j : Fin N.n} {x : V}

/-- The part of the surface of a net that its sites cover. -/
def covered : Set V := {x | x ∈ N.S ∧ N.Near 12 x}

/-- The sites of a net are pairwise different. -/
theorem site_injective : Function.Injective N.site := fun i j h => by
  by_contra hij
  have := N.sep i j hij
  rw [h, sub_self, norm_zero] at this
  exact absurd this (by norm_num)

/-- **Cells agree up to the cut-off**: the cell of a site of a net is the part of its official
restricted Voronoi cell on the surface that lies within two units of the site. -/
theorem cell_eq_inter_closedBall : N.cell i =
    restrictedCell N.S (range N.site) (N.site i) ∩ Metric.closedBall (N.site i) 2 := by
  ext x
  simp only [SiteNet.cell, restrictedCell, Published2.Voronoi.cell, dist_eq_norm, mem_inter_iff,
    mem_ofPred_eq, forall_mem_range, mem_closedBall_iff_norm]
  tauto

variable {N}

/-- A point of the covered part lies in the cells of the sites to which it is nearest. -/
theorem mem_restrictedCell_covered_iff (hx : x ∈ covered N) :
    x ∈ restrictedCell (covered N) (range N.site) (N.site i) ↔ x ∈ N.cell i := by
  rw [cell_eq_inter_closedBall]
  refine ⟨fun h => ⟨⟨hx.1, h.2⟩, ?_⟩, fun h => ⟨hx, h.1.2⟩⟩
  obtain ⟨k, hk⟩ := N.cover x hx.1 hx.2
  refine mem_closedBall_iff_norm.2 ?_
  have := h.2 _ (mem_range_self k)
  rw [dist_eq_norm, dist_eq_norm] at this
  linarith

/-- **Cells near the core agree**: the cell of a site near the core of a net is its official
restricted Voronoi cell on the covered part of the surface. -/
theorem cell_eq (hi : N.Deep i) :
    N.cell i = restrictedCell (covered N) (range N.site) (N.site i) := by
  ext x
  constructor
  · intro h
    have hx : x ∈ covered N := ⟨h.1, (hi.near_of_mem_cell h).mono (by norm_num)⟩
    exact (mem_restrictedCell_covered_iff hx).2 h
  · exact fun h => (mem_restrictedCell_covered_iff h.1).1 h

/-- **Sides near the core agree**: the cell of a site near the core of a net has two different
points in common with the cell of another site exactly if the two sites are joined in the official
Delaunay graph of the covered part of the surface. -/
theorem adj_iff (hi : N.Deep i) : N.Adj i j ↔
    (delaunayGraph (covered N) (range N.site)).Adj ⟨N.site i, mem_range_self i⟩
      ⟨N.site j, mem_range_self j⟩ := by
  constructor
  · intro h
    obtain ⟨p, q, hpq, he⟩ := hi.exists_two_corners h
    have hp : p ∈ {x | x ∈ N.cell i ∩ N.cell j ∧ N.IsCorner x} := he ▸ Or.inl rfl
    have hq : q ∈ {x | x ∈ N.cell i ∩ N.cell j ∧ N.IsCorner x} := he ▸ Or.inr rfl
    obtain ⟨x, hx, hc⟩ := ((hi.isPreconnected_inter h.1.symm).infinite_of_nontrivial
      ⟨p, hp.1, q, hq.1, hpq⟩).exists_notMem_finite (toFinite {p, q})
    rw [← he] at hc
    have hcov : x ∈ covered N := ⟨hx.1.1, (hi.near_of_mem_cell hx.1).mono (by norm_num)⟩
    refine ⟨fun e => h.1 (site_injective N (congrArg Subtype.val e)), x,
      ⟨(mem_restrictedCell_covered_iff hcov).2 hx.1, (mem_restrictedCell_covered_iff hcov).2 hx.2⟩,
      ?_⟩
    rintro ⟨_, k, rfl⟩ hk
    by_contra hne
    push Not at hne
    exact hc ⟨hx, i, j, k, h.1, fun e => hne.1 (by rw [e]), fun e => hne.2 (by rw [e]), hx.1, hx.2,
      (mem_restrictedCell_covered_iff hcov).1 hk⟩
  · rintro ⟨hne, x, ⟨hxi, hxj⟩, h⟩
    have hcov : x ∈ covered N := hxi.1
    have hk : ∀ k, x ∈ N.cell k → k = i ∨ k = j := fun k hk =>
      (h ⟨N.site k, mem_range_self k⟩ ((mem_restrictedCell_covered_iff hcov).2 hk)).imp
        (fun e => site_injective N (congrArg Subtype.val e))
        fun e => site_injective N (congrArg Subtype.val e)
    refine hi.adj_of_not_isCorner (fun e => hne (by subst e; rfl))
      ⟨(mem_restrictedCell_covered_iff hcov).1 hxi, (mem_restrictedCell_covered_iff hcov).1 hxj⟩ ?_
    rintro ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
    rcases hk a ha with rfl | rfl <;> rcases hk b hb with rfl | rfl <;>
      rcases hk c hc with rfl | rfl <;> simp_all

section Closed

variable (hK : N.S ⊆ N.K)
include hK

/-- If the core of a net is the whole surface, its sites cover the surface. -/
theorem covered_eq : covered N = N.S :=
  Subset.antisymm (fun _ h => h.1) fun _ h => ⟨h, SiteNet.near_of_mem (hK h) (by norm_num)⟩

theorem deep_of_subset (i : Fin N.n) : N.Deep i :=
  SiteNet.near_of_mem (hK (N.site_mem i)) (by norm_num)

/-- If the core of a net is the whole surface, the cell of every site is its official restricted
Voronoi cell on the surface. -/
theorem cell_eq_of_subset (i : Fin N.n) :
    N.cell i = restrictedCell N.S (range N.site) (N.site i) := by
  rw [cell_eq (deep_of_subset hK i), covered_eq hK]

/-- If the core of a net is the whole surface, the cells of two sites share a side exactly if the
sites are joined in the official Delaunay graph of the surface. -/
theorem adj_iff_of_subset (i j : Fin N.n) : N.Adj i j ↔
    (delaunayGraph N.S (range N.site)).Adj ⟨N.site i, mem_range_self i⟩
      ⟨N.site j, mem_range_self j⟩ := by
  rw [adj_iff (deep_of_subset hK i), covered_eq hK]

end Closed

end Published2.Links.Voronoi
