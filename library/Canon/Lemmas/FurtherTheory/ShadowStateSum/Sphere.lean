/-
Closed surfaces as polyhedra with one region.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.TetrahedralSphere
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# Surfaces with one region

A connected polyhedron without singular points is its only region.  The boundary of a tetrahedron
in four-space is such a polyhedron, with four vertices, six edges and four triangles.

## Main results

* `FurtherTheory.uniqueRegion`: the region of a connected closed surface.
* `FurtherTheory.finsum_faces_sphere`: sums over the faces of the boundary of a tetrahedron.
-/

namespace FurtherTheory

open Geometry Geometry.SimplicialComplex

/-- The barycentre of a face lies in the polyhedron. -/
theorem centroid_mem_space {E : Type*} [AddCommGroup E] [Module ℝ E] {T : SimplicialComplex ℝ E}
    {s : Finset E} (hs : s ∈ T.faces) : s.centroid ℝ id ∈ T.space :=
  T.convexHull_subset_space hs (by
    simpa using s.centroid_mem_convexHull (R := ℝ) (T.nonempty_of_mem_faces hs))

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The regions of a connected polyhedron without singular points are the whole. -/
theorem coe_region_eq_space {X : Set E} (hX : discPoints X = X) (hc : IsPreconnected X)
    (Y : Regions X) : Y.1 = X := by
  obtain ⟨x, hx, h⟩ := Y.2
  rw [h, regionAt, hX]
  exact hc.connectedComponentIn (hX.le hx)

/-- A connected polyhedron without singular points has one region. -/
abbrev uniqueRegion {X : Set E} (hX : discPoints X = X) (hc : IsPreconnected X)
    (Y : Regions X) : Unique (Regions X) where
  default := Y
  uniq Z := Subtype.ext ((coe_region_eq_space hX hc Z).trans (coe_region_eq_space hX hc Y).symm)

end Surface

open TetrahedralSphere CoordinateSurface

/-- The sphere as the region of itself. -/
def sphereRegion : Regions sphere.space :=
  have h : basis 0 ∈ discPoints sphere.space := by
    rw [discPoints_sphere, sphere, mem_space_tetra]
    exact ⟨fun i => by simp [basis, Pi.single_apply]; split_ifs <;> norm_num, by simp [basis],
      1, by simp [basis]⟩
  ⟨sphere.space, basis 0, h, (regionAt_sphere h).symm⟩

/-- The boundary of a tetrahedron has four vertices, six edges and four triangles. -/
theorem finsum_faces_sphere {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ᶠ s : sphere.faces, f (s : Finset (Fin 4 → ℝ)).card = 4 • f 1 + 6 • f 2 + 4 • f 3 := by
  classical
  let S : Finset (Finset (Fin 4)) := Finset.univ.filter fun u => u.Nonempty ∧ u ≠ Finset.univ
  have h : sphere.faces = ↑(S.image fun u => u.image basis) := by
    ext s
    simp [sphere, CoordinateSurface.mem_faces_iff, S, mem_tetraFaces]
  rw [finsum_subtype_eq_finsum_cond (f := fun s : Finset (Fin 4 → ℝ) => f s.card)
      (fun s => s ∈ sphere.faces),
    finsum_cond_eq_sum_of_cond_iff (t := S.image fun u => u.image basis) _
      (fun {s} _ => by rw [h]; exact Finset.mem_coe),
    Finset.sum_image fun a _ c _ h => Finset.image_injective basis_injective h]
  simp only [Finset.card_image_of_injective _ basis_injective]
  rw [Finset.sum_comp f Finset.card, show S.image Finset.card = {1, 2, 3} by decide +kernel]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ← add_assoc]
  rfl

end FurtherTheory
