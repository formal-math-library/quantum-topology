/-
A homeomorphism that matches the solid tori of two tubes of a link matches their neighbourhoods,
their exteriors and their boundary tori.
-/
import Canon.Lemmas.Knot.TubeUnique

/-!
# Homeomorphisms matching the solid tori of two tubes

Let `T` and `T'` be two tubes of a link in a Hausdorff 3-manifold `M`.  A homeomorphism of `M`
that carries each solid torus of `T` onto the corresponding solid torus of `T'` carries the closed
and the open neighbourhood, the exterior and each boundary torus of `T` onto those of `T'`.  The
homeomorphism need not fix the link.

## Main statements

* `Knot.Tube.image_eq_of_image_solidTorus_eq`: the statement above.
-/

open scoped Manifold ContDiff Topology
open Set Metric

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A homeomorphism that carries each solid torus of the tube `T` onto the corresponding solid
torus of the tube `T'` carries the closed and the open neighbourhood, the exterior and each
boundary torus of `T` onto those of `T'`. -/
theorem image_eq_of_image_solidTorus_eq [T2Space M] {T T' : Tube L} (h : M ≃ₜ M)
    (hsolid : ∀ i, h '' (T i '' (univ ×ˢ closedBall (0 : ℂ) 1)) =
      T' i '' (univ ×ˢ closedBall (0 : ℂ) 1)) :
    h '' T.closedTube = T'.closedTube ∧ h '' T.openTube = T'.openTube ∧
      h '' T.exterior = T'.exterior ∧ ∀ i, h '' T.boundaryTorus i = T'.boundaryTorus i := by
  have hclosed : h '' T.closedTube = T'.closedTube := by
    simp only [closedTube, image_iUnion, hsolid]
  have hfront : h '' (⋃ i, T.boundaryTorus i) = ⋃ i, T'.boundaryTorus i := by
    rw [← T.frontier_closedTube, ← T'.frontier_closedTube, ← hclosed, h.image_frontier]
  -- a homeomorphism that matches the solid tori and the unions of the boundary tori matches
  -- the boundary tori one by one
  have hsub : ∀ (S S' : Tube L) (g : M ≃ₜ M),
      (∀ i, g '' (S i '' (univ ×ˢ closedBall (0 : ℂ) 1)) =
        S' i '' (univ ×ˢ closedBall (0 : ℂ) 1)) →
      g '' (⋃ i, S.boundaryTorus i) = ⋃ i, S'.boundaryTorus i →
      ∀ i, g '' S.boundaryTorus i ⊆ S'.boundaryTorus i := by
    rintro S S' g hg hg' i _ ⟨x, hx, rfl⟩
    have h1 : g x ∈ ⋃ j, S'.boundaryTorus j := by
      rw [← hg']
      exact mem_image_of_mem g (mem_iUnion.2 ⟨i, hx⟩)
    have h2 : g x ∈ S' i '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
      rw [← hg i]
      refine mem_image_of_mem g ?_
      obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hx
      exact ⟨q, ⟨mem_univ _, sphere_subset_closedBall hq⟩, rfl⟩
    obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, hq⟩ := mem_iUnion.1 h1
    obtain ⟨⟨t', w'⟩, -, hq'⟩ := h2
    obtain ⟨rfl, -, -⟩ := S'.injective (hq.trans hq'.symm)
    exact ⟨(t, w), ⟨mem_univ _, hw⟩, hq⟩
  have hbd : ∀ i, h '' T.boundaryTorus i = T'.boundaryTorus i := by
    intro i
    refine Subset.antisymm (hsub T T' h hsolid hfront i) fun y hy => ?_
    have hsi : ∀ S : Set M, h.symm '' (h '' S) = S := fun S => by
      rw [← image_comp, h.symm_comp_self, image_id]
    have h1 := hsub T' T h.symm (fun j => by rw [← hsolid j, hsi])
      (by rw [← hfront, hsi]) i
    exact ⟨h.symm y, h1 (mem_image_of_mem _ hy), h.apply_symm_apply y⟩
  have hopen : h '' T.openTube = T'.openTube := by
    rw [T.openTube_eq_diff, T'.openTube_eq_diff, image_sdiff h.injective, hclosed, hfront]
  refine ⟨hclosed, hopen, ?_, hbd⟩
  rw [exterior, exterior, image_compl_eq h.bijective, hopen]

end Knot.Tube
