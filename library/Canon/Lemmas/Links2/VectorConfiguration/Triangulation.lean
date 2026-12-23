import Canon.Lemmas.Links2.VectorConfiguration.Hull
import Canon.Published2.VectorConfiguration.Triangulation
import Mathlib.Geometry.Convex.Cone.Face.Basic

/-!
# First properties of triangulations of vector configurations

Every vector of the cone lies in the relative interior of the cone over exactly one cell, and a
triangulation induces one on each face of the cone.
-/

namespace Published2.VectorConfiguration

open PointedCone

variable {𝕜 J V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] {v : J → V} {A : Set J} {T : Set (Finset J)} {x : V}

/-- **Every vector of the cone lies in the relative interior of the cone over exactly one cell.** -/
theorem IsTriangulation.existsUnique_cell (h : IsTriangulation 𝕜 v A T) (hx : x ∈ hull 𝕜 (v '' A)) :
    ∃! C, C ∈ T ∧ ∃ c : J → 𝕜, (∀ j ∈ C, 0 < c j) ∧ ∑ j ∈ C, c j • v j = x := by
  obtain ⟨C, hC, hxC⟩ := h.cover x hx
  obtain ⟨D, hD, hc⟩ := exists_subset_pos hxC
  replace hD := h.mem_of_subset C hC D (by exact_mod_cast hD)
  refine ⟨D, ⟨hD, hc⟩, fun E hE ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := hc
  obtain ⟨hE, b, hb, he⟩ := hE
  have hxD : ∑ j ∈ D, c j • v j ∈ hull 𝕜 (v '' D) :=
    mem_hull_image_iff.2 ⟨c, fun j hj ↦ (hc j hj).le, rfl⟩
  have hxE : ∑ j ∈ D, c j • v j ∈ hull 𝕜 (v '' E) :=
    mem_hull_image_iff.2 ⟨b, fun j hj ↦ (hb j hj).le, he⟩
  have hED := subset_of_pos_mem_hull (h.linearIndepOn E hE) subset_rfl Set.inter_subset_left hb
    (he ▸ h.inter E hE D hD ⟨hxE, hxD⟩)
  have hDE := subset_of_pos_mem_hull (h.linearIndepOn D hD) subset_rfl Set.inter_subset_left hc
    (h.inter D hD E hE ⟨hxD, hxE⟩)
  exact Finset.Subset.antisymm (fun j hj ↦ by simpa using (hED hj).2)
    fun j hj ↦ by simpa using (hDE hj).2

/-- A simplicial cone is triangulated by its faces, whatever other vectors it contains. -/
theorem isTriangulation_subsets {B : Finset J} (hB : LinearIndepOn 𝕜 v (B : Set J))
    (hBA : (B : Set J) ⊆ A) (hA : ∀ j ∈ A, v j ∈ hull 𝕜 (v '' B)) :
    IsTriangulation 𝕜 v A {C | C ⊆ B} where
  finite := by
    classical
    exact B.powerset.finite_toSet.subset fun C hC ↦ by simpa using hC
  subset C hC j hj := hBA (hC hj)
  linearIndepOn C hC := hB.mono (by exact_mod_cast hC)
  mem_of_subset C hC D hD := hD.trans hC
  cover x hx := ⟨B, Finset.Subset.refl B,
    Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact hA j hj) hx⟩
  inter C hC D hD := hull_inf_hull_le hB (by exact_mod_cast hC) (by exact_mod_cast hD)

/-- If a combination with positive coefficients of vectors of the configuration lies in a face of
the cone, then so do the vectors. -/
theorem mem_face_of_sum_mem {F : PointedCone 𝕜 V} (hF : F.IsFaceOf (hull 𝕜 (v '' A)))
    {D : Finset J} (hD : (D : Set J) ⊆ A) {c : J → 𝕜} (hc : ∀ j ∈ D, 0 < c j)
    (h : ∑ j ∈ D, c j • v j ∈ F) {j : J} (hj : j ∈ D) : v j ∈ F := by
  refine hF.mem_of_sum_smul_mem (ι := D) (f := fun i ↦ v i) (c := fun i ↦ c i)
    (fun i ↦ subset_hull ⟨i, hD i.2, rfl⟩) (fun i ↦ (hc i i.2).le) ?_ ⟨j, hj⟩ (hc j hj)
  rwa [Finset.sum_coe_sort D fun i ↦ c i • v i]

/-- A face of the cone over a vector configuration is the cone over the vectors that lie in it. -/
theorem hull_face {F : PointedCone 𝕜 V} (hF : F.IsFaceOf (hull 𝕜 (v '' A))) :
    hull 𝕜 (v '' {j ∈ A | v j ∈ F}) = F := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx ↦ ?_
  · rintro _ ⟨j, hj, rfl⟩
    exact hj.2
  · obtain ⟨D, hD, c, hc, rfl⟩ := exists_subset_pos (hF.le hx)
    exact sum_mem fun j hj ↦ smul_mem _ (hc j hj).le
      (subset_hull ⟨j, ⟨hD hj, mem_face_of_sum_mem hF hD hc hx hj⟩, rfl⟩)

/-- **A triangulation of a vector configuration induces a triangulation of the configuration of the
vectors in a face.** -/
theorem IsTriangulation.faceTrace (h : IsTriangulation 𝕜 v A T) {F : PointedCone 𝕜 V}
    (hF : F.IsFaceOf (hull 𝕜 (v '' A))) :
    IsTriangulation 𝕜 v {j ∈ A | v j ∈ F} (faceTrace v T F) where
  finite := h.finite.subset fun _ hC ↦ hC.1
  subset C hC j hj := ⟨h.subset C hC.1 hj, hC.2 j hj⟩
  linearIndepOn C hC := h.linearIndepOn C hC.1
  mem_of_subset C hC D hD := ⟨h.mem_of_subset C hC.1 D hD, fun j hj ↦ hC.2 j (hD hj)⟩
  cover x hx := by
    rw [hull_face hF] at hx
    obtain ⟨C, ⟨hC, c, hc, rfl⟩, -⟩ := h.existsUnique_cell (hF.le hx)
    exact ⟨C, ⟨hC, fun j ↦ mem_face_of_sum_mem hF (h.subset C hC) hc hx⟩,
      mem_hull_image_iff.2 ⟨c, fun j hj ↦ (hc j hj).le, rfl⟩⟩
  inter C hC D hD := h.inter C hC.1 D hD.1

end Published2.VectorConfiguration
