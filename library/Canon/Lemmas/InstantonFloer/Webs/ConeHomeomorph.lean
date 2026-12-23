/-
The cones on six arcs between four points of the sphere are homeomorphic.
-/
import Canon.Lemmas.InstantonFloer.Webs.OppositeArcs
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Tetrahedral

/-!
# Homeomorphisms of cones

A cone whose faces meet only in common faces is homeomorphic to the set of its coordinates.  The
third local model of a foam is the cone on four points of the sphere and six arcs between them.  The
coordinates are the same for all four points, so these cones are homeomorphic, with apex at apex.

## Main results

* `ConeMotion.IsEmbedded.exists_homeomorph`: the coordinates of a cone.
* `InstantonWeb.StandardPosition.exists_homeomorph_tetrahedralCone`: the local models of tetrahedral
  points are homeomorphic to the cone on the edges of a regular tetrahedron.
-/

open Set Function InstantonWeb InstantonWeb.Tetrahedron ConeMotion
open FoamBifolds (tetrahedralCone tetrahedronVertex)

noncomputable section

namespace ConeMotion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  {F : Set (Set ι)} {w : ι → E}

/-- **The coordinates of a cone:** a cone whose faces meet only in common faces is homeomorphic to
the set of its coordinates. -/
theorem IsEmbedded.exists_homeomorph (hw : IsEmbedded F w) :
    ∃ e : coords F ≃ₜ cone F w, ∀ a, (e a : E) = ∑ i, (a : ι → ℝ) i • w i := by
  obtain ⟨ε, hε, h⟩ := hw.exists_pos_mul_norm_le
  let f : coords F → E := fun a => ∑ i, (a : ι → ℝ) i • w i
  have hf : Topology.IsEmbedding f := by
    have h1 : AntilipschitzWith (Real.toNNReal ε⁻¹) f :=
      AntilipschitzWith.of_le_mul_dist fun a b => by
        rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.2 hε.le),
          ← div_eq_inv_mul, le_div_iff₀' hε]
        simpa [f, sub_smul, Finset.sum_sub_distrib] using h a a.2 b b.2
    have h2 : LipschitzWith (Real.toNNReal (Fintype.card ι * ‖w‖)) f :=
      LipschitzWith.of_dist_le_mul fun a b => by
        rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
        simpa [f, sub_smul, Finset.sum_sub_distrib] using norm_sum_smul_le (a.1 - b.1) w
    exact (h1.isUniformEmbedding h2.uniformContinuous).isEmbedding
  refine ⟨hf.toHomeomorph.trans (.setCongr ?_), fun a => rfl⟩
  ext x
  simp [f, cone]

end ConeMotion

namespace InstantonWeb.StandardPosition

variable {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space}

/-- The cone on the edges of a regular tetrahedron is one of the cones on six arcs. -/
theorem tetrahedralModel_corner :
    tetrahedralModel corner (Supplements.FoamVertices.shortMiddle corner) = tetrahedralCone := by
  rw [Supplements.FoamVertices.tetrahedralModel_eq
    Supplements.FoamVertices.isTetrahedralData_corner fun j k hjk e => ?_]
  · have hv (j) : tetrahedronVertex j = √3 • corner j := by
      rw [show corner j = (√3)⁻¹ • tetrahedronVertex j from rfl, smul_inv_smul₀ (by positivity)]
    ext z
    refine and_congr_right fun _ => ⟨?_, ?_⟩ <;> rintro ⟨j, k, s, t, hs, ht, e⟩
    · refine ⟨j, k, s / √3, t / √3, by positivity, by positivity, ?_⟩
      rw [e, hv, hv, smul_smul, smul_smul, div_mul_cancel₀ _ (by positivity),
        div_mul_cancel₀ _ (by positivity)]
    · exact ⟨j, k, s * √3, t * √3, by positivity, by positivity, by
        rw [e, hv, hv, smul_smul, smul_smul]⟩
  · have := congrArg (inner ℝ (corner j)) e
    rw [inner_add_right, inner_corner, inner_corner, if_pos rfl, if_neg hjk.ne, inner_zero_right]
      at this
    norm_num at this

/-- **The cones on six arcs between four points of the sphere are homeomorphic** to the cone on the
edges of a regular tetrahedron, with apex at apex. -/
theorem exists_homeomorph_tetrahedralCone (h : IsTetrahedralData v mid) :
    ∃ e : tetrahedralModel v mid ≃ₜ tetrahedralCone,
      ∀ x : tetrahedralModel v mid, (x : SpaceTime) = 0 → (e x : SpaceTime) = 0 := by
  have h' := Supplements.FoamVertices.isTetrahedralData_corner
  obtain ⟨e, he⟩ := (isEmbedded_space (isEmbedded_corners h)).exists_homeomorph
  obtain ⟨e', he'⟩ := (isEmbedded_space (isEmbedded_corners h')).exists_homeomorph
  rw [← tetrahedralModel_corner, tetrahedralModel_eq_cone h, tetrahedralModel_eq_cone h']
  refine ⟨e.symm.trans e', fun x hx => ?_⟩
  have h1 : (e.symm x : Fin 4 × Fin 4 → ℝ) = 0 := by
    refine isEmbedded_space (isEmbedded_corners h) (e.symm x).2
      ⟨le_rfl, _, ⟨0, 1, zero_ne_one, rfl⟩, by simp⟩ ?_
    have h2 := he (e.symm x)
    rw [e.apply_symm_apply, hx] at h2
    simpa using h2.symm
  rw [Homeomorph.trans_apply, he', h1]
  simp

end InstantonWeb.StandardPosition
