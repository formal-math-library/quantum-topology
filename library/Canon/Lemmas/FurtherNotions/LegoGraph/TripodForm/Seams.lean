/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.ThinTriangle

/-!
# Maps of the pair of pants which keep the tripod

A map of the standard pair of pants which carries the standard tripod into itself carries the
standard seams to themselves up to isotopy: first the seams go to a thin triangle around the tripod,
and the map leaves that triangle in the lower half, where any two triangles correspond.

## Main result

* `FurtherNotions.LegoGraph.exists_image_edge_of_tripod`: the seams go back.
-/

open Set Metric Jordan Surface Surface.Planar BordismPresentation
open BordismPresentation.SeamOrientation (corner edge)

noncomputable section

namespace FurtherNotions.LegoGraph

/-- The standard seams form a triangle. -/
theorem isTriangle_edge : IsTriangle edge where
  isArc {i j k} hij hjk hki := by
    have h : IsArc (edge i) (corner (i + 1)) (corner (i + 2)) :=
      isArc_segment fun e => by simpa using PantsParity.corner_injective e
    rcases (by decide : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i → (j = i + 1 ∧ k = i + 2) ∨
      (j = i + 2 ∧ k = i + 1)) i j k hij hjk hki with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, h.symm]
  subset {i j k} hij hjk hki z hz := by
    rcases PantsParity.triangle_subset (SeamOrientation.edge_subset i hz) with h | ⟨m, rfl⟩
    · refine Or.inl ⟨h, ?_⟩
      have him : ∀ m, (corner m).im < 0 := fun m => by
        fin_cases m <;> norm_num [corner, leftPoint, rightPoint, outerPoint]
      exact (convex_halfSpace_im_lt 0).segment_subset (him _) (him _) hz
    · rcases (by decide : ∀ i j k m : Fin 3, i ≠ j → j ≠ k → k ≠ i → m ≠ i → m = j ∨ m = k)
        i j k m hij hjk hki (PantsParity.corner_mem_edge_iff.1 hz) with rfl | rfl
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  inter_eq {i j k} hij hjk hki := by
    refine subset_antisymm (fun z hz => ?_) (singleton_subset_iff.2
      ⟨PantsParity.corner_mem_edge_iff.2 hki, PantsParity.corner_mem_edge_iff.2 hjk.symm⟩)
    have h1 := (SeamOrientation.form_ofPlane_of_mem_edge hz.1).1
    have h2 := (SeamOrientation.form_ofPlane_of_mem_edge hz.2).1
    suffices SeamOrientation.ofPlane z = legDir k by
      rw [mem_singleton_iff, ← toPlane_legDir, ← this, SeamOrientation.toPlane_ofPlane]
    generalize SeamOrientation.ofPlane z = w at h1 h2
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl hij
      | exact absurd rfl hjk
      | exact absurd rfl hki
      | simp [SeamOrientation.form] at h1 h2
        apply Complex.ext <;> simp [legDir] <;> linarith

/-- An injective map of the pair of pants which permutes the lowest points carries a triangle in the
preimage of the lower half to a triangle. -/
theorem IsTriangle.image_of_subset {A : Fin 3 → Set ℂ} (hA : IsTriangle A) {g : ℂ → ℂ}
    (hc : ContinuousOn g (openHoledDisc 2 pantsHoles ∪ range corner))
    (hi : InjOn g (openHoledDisc 2 pantsHoles ∪ range corner)) {π : Equiv.Perm (Fin 3)}
    (hπ : ∀ k, g (corner k) = corner (π k)) (hAg : ∀ i, A i ⊆ g ⁻¹' lowerPants ∪ range corner) :
    IsTriangle fun i => g '' A (π.symm i) := by
  have hne : ∀ {i j}, i ≠ j → π.symm i ≠ π.symm j := fun h => π.symm.injective.ne h
  have hg : ∀ i, g (corner (π.symm i)) = corner i := fun i => by rw [hπ, π.apply_symm_apply]
  have hsub : ∀ {i j k}, i ≠ j → j ≠ k → k ≠ i →
      A i ⊆ openHoledDisc 2 pantsHoles ∪ range corner := fun hij hjk hki z hz =>
    (hA.subset hij hjk hki hz).imp (fun h => h.1) fun h => by
      rcases h with rfl | rfl <;> exact mem_range_self _
  refine ⟨fun {i j k} hij hjk hki => ?_, fun {i j k} hij hjk hki => ?_,
    fun {i j k} hij hjk hki => ?_⟩
  · have hs := hsub (hne hij) (hne hjk) (hne hki)
    have := (hA.isArc (hne hij) (hne hjk) (hne hki)).image (hc.mono hs) (hi.mono hs)
    rwa [hg, hg] at this
  · rintro _ ⟨z, hz, rfl⟩
    rcases hA.subset (hne hij) (hne hjk) (hne hki) hz with h | rfl | rfl
    · exact Or.inl ((hAg _ hz).resolve_right fun ⟨m, hm⟩ => corner_notMem m (hm ▸ h))
    · exact Or.inr (Or.inl (hg j))
    · exact Or.inr (Or.inr (hg k))
  · rw [← hi.image_inter (hsub (hne hij) (hne hjk) (hne hki)) (hsub (hne hjk) (hne hki) (hne hij)),
      hA.inter_eq (hne hij) (hne hjk) (hne hki), image_singleton, hg]

/-- **The tripod determines the seams.**  A map of the pair of pants which carries the standard
tripod into itself carries the standard seams to themselves, up to homeomorphisms of the plane which
move only points of the open lower half. -/
theorem exists_image_edge_of_tripod {g : ℂ → ℂ}
    (hc : ContinuousOn g (openHoledDisc 2 pantsHoles ∪ range corner))
    (hi : InjOn g (openHoledDisc 2 pantsHoles ∪ range corner))
    (hm : MapsTo g (openHoledDisc 2 pantsHoles) (openHoledDisc 2 pantsHoles))
    {π : Equiv.Perm (Fin 3)} (hπ : ∀ k, g (corner k) = corner (π k))
    (ht : ∀ k, MapsTo g (segment ℝ (-Complex.I) (corner k))
      (⋃ j, segment ℝ (-Complex.I) (corner j))) :
    ∃ u₁ u₂ : ℂ ≃ₜ ℂ, (∀ z ∉ lowerPants, u₁ z = z) ∧ (∀ z ∉ lowerPants, u₂ z = z) ∧
      ∀ k, u₂ '' (g '' (u₁ '' edge k)) = edge (π k) := by
  have hv : ∀ k, corner k ∈ vertices 2 pantsHoles := fun k =>
    PantsParity.range_corner ▸ mem_range_self k
  have hopen : IsOpen lowerPants := by
    obtain ⟨J, hJ, hin, -⟩ := exists_isJordanCurve_lowerPants
    exact hin ▸ hJ.isOpen_inside
  have hleg : ∀ k, ∀ z ∈ segment ℝ (-Complex.I) (corner k), z ∈ openHoledDisc 2 pantsHoles →
      z ∈ lowerPants := fun k z hz hzo =>
    (isTripod_segment.subset _ (hv k) hz).resolve_right fun h =>
      (PantsModel.vertices_subset (hv k)).2 (PantsModel.inner_eq ▸ (h : z = corner k) ▸ hzo)
  obtain ⟨A, hA, hAU⟩ := exists_isTriangle (U := lowerPants ∩ g ⁻¹' lowerPants)
    ((hc.mono fun z hz => Or.inl hz.1).isOpen_inter_preimage hopen hopen) inter_subset_left
    fun k z hz => by
      have hzl := (isTripod_segment.subset _ (hv k) hz.1).resolve_right hz.2
      obtain ⟨j, hj⟩ := mem_iUnion.1 (ht k hz.1)
      exact ⟨hzl, hleg j _ hj (hm hzl.1)⟩
  obtain ⟨u₁, h₁, e₁⟩ := exists_homeomorph_triangle isTriangle_edge hA
  obtain ⟨u₂, h₂, e₂⟩ := exists_homeomorph_triangle
    (hA.image_of_subset hc hi hπ fun i => (hAU i).trans
      (union_subset_union_left _ inter_subset_right)) isTriangle_edge
  refine ⟨u₁, u₂, h₁, h₂, fun k => ?_⟩
  have h := e₂ (π k)
  rwa [π.symm_apply_apply, ← e₁] at h

end FurtherNotions.LegoGraph
