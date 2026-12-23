/-
Nearby points of a surface are joined by smooth paths of the surface.
-/
import Canon.Lemmas.GordonLitherland.Potential
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Manifold.ChartLinearChange

/-!
# Smooth joining in a surface

A set that a chart carries onto a convex piece of space is smoothly joined near each point, since
segments of the piece, run through with a smooth transition, pull back to smooth paths.  Both
surfaces of a crossed pair are of this kind at every point.

## Main results

* `Knot.GordonLitherland.exists_joined_nhd_of_chart`.
* `Knot.GordonLitherland.IsCrossedPair.exists_joined_nhd_left`,
  `Knot.GordonLitherland.IsCrossedPair.exists_joined_nhd_right`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Knot.GordonLitherland

/-- A set that is a convex piece in a chart has small neighbourhoods in which smooth paths run to
every point from the centre. -/
theorem exists_joined_nhd_of_chart {φ : OpenPartialHomeomorph E3 E3}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) {X M : Set E3} (hM : Convex ℝ M)
    (hX : φ '' (φ.source ∩ X) = φ.target ∩ M) {x : E3} (hx : x ∈ φ.source) (hxX : x ∈ X)
    {U : Set E3} (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝[X] x, x ∈ V ∧ V ⊆ U ∩ X ∧ ∀ y ∈ V, ∃ γ, IsSmoothPathIn V x y γ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (φ.open_target.mem_nhds (φ.map_source hx))
    (φ.tendsto_symm hx hU : φ.symm ⁻¹' U ∈ 𝓝 (φ x)))
  set W := ball (φ x) r ∩ M with hW
  have hxW : φ x ∈ W := ⟨mem_ball_self hr, (hX.subset (mem_image_of_mem φ ⟨hx, hxX⟩)).2⟩
  have hWc : Convex ℝ W := (convex_ball _ _).inter hM
  have hV : ∀ w ∈ W, φ.symm w ∈ U ∩ X := fun w hw => by
    refine ⟨(hball hw.1).2, ?_⟩
    obtain ⟨z, hz, rfl⟩ := hX.symm.subset ⟨(hball hw.1).1, hw.2⟩
    rw [φ.left_inv hz.1]
    exact hz.2
  refine ⟨φ.symm '' W, ?_, ⟨φ x, hxW, φ.left_inv hx⟩, image_subset_iff.2 hV, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (φ.open_source.mem_nhds hx),
      nhdsWithin_le_nhds ((φ.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ hr)),
      self_mem_nhdsWithin] with z hzs hzr hzX
    exact ⟨φ z, ⟨hzr, (hX.subset (mem_image_of_mem φ ⟨hzs, hzX⟩)).2⟩, φ.left_inv hzs⟩
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨fun t => φ.symm (φ x + Real.smoothTransition t • (w - φ x)), ?_, fun t ht => ?_,
    fun t ht => ?_, fun t => mem_image_of_mem _ ?_⟩
  · have hsm : ContDiff ℝ ∞ fun t : ℝ => φ x + Real.smoothTransition t • (w - φ x) :=
      contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
    have hs : ContDiffOn ℝ ∞ φ.symm φ.target :=
      contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)
    exact contDiff_iff_contDiffAt.2 fun t => (hs.contDiffAt (φ.open_target.mem_nhds (hball
      (hWc.add_smul_sub_mem hxW hw
        ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩).1).1)).comp t
      hsm.contDiffAt
  · simp [Real.smoothTransition.zero_of_nonpos ht, φ.left_inv hx]
  · simp [Real.smoothTransition.one_of_one_le ht]
  · exact hWc.add_smul_sub_mem hxW hw
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

/-- A coordinate half plane is convex. -/
private theorem convex_halfPlane (i j : Fin 3) : Convex ℝ {y : E3 | y i = 0 ∧ 0 ≤ y j} :=
  (convex_hyperplane (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) i).isLinear 0).inter
    (convex_halfSpace_ge (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) j).isLinear 0)

/-- A coordinate plane is convex. -/
private theorem convex_plane (i : Fin 3) : Convex ℝ {y : E3 | y i = 0} :=
  convex_hyperplane (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) i).isLinear 0

variable {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m} {F S : Set E3}

/-- The first surface of a crossed pair is smoothly joined near each of its points. -/
theorem IsCrossedPair.exists_joined_nhd_left (h : IsCrossedPair L c F S) {x : E3} (hx : x ∈ F)
    {U : Set E3} (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝[F] x, x ∈ V ∧ V ⊆ U ∩ F ∧ ∀ y ∈ V, ∃ γ, IsSmoothPathIn V x y γ := by
  by_cases hxL : x ∈ L.carrier
  · obtain ⟨φ, hφ, hxs, hF, -, -⟩ := h.exists_chart_edge x hxL
    exact exists_joined_nhd_of_chart hφ (convex_halfPlane 0 1) hF hxs hx hU
  · obtain ⟨φ, hφ, hxs, hF⟩ := h.isSurfaceAt_left x ⟨hx, hxL⟩
    exact exists_joined_nhd_of_chart hφ (convex_plane 0) hF hxs hx hU

/-- The second surface of a crossed pair is smoothly joined near each of its points. -/
theorem IsCrossedPair.exists_joined_nhd_right (h : IsCrossedPair L c F S) {x : E3} (hx : x ∈ S)
    {U : Set E3} (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝[S] x, x ∈ V ∧ V ⊆ U ∩ S ∧ ∀ y ∈ V, ∃ γ, IsSmoothPathIn V x y γ := by
  by_cases hxL : x ∈ L.carrier
  · obtain ⟨φ, hφ, hxs, -, hS, -⟩ := h.exists_chart_edge x hxL
    exact exists_joined_nhd_of_chart hφ (convex_halfPlane 1 0) hS hxs hx hU
  · obtain ⟨φ, hφ, hxs, hS⟩ := h.isSurfaceAt_right x ⟨hx, hxL⟩
    exact exists_joined_nhd_of_chart hφ (convex_plane 0) hS hxs hx hU

end Knot.GordonLitherland
