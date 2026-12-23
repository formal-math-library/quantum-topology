/-
Parallel frames near the singular set of a model connection, on the double cover.
-/
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Arc
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Connected
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Cover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.LinkFrame
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Tangent
import Canon.Lemmas.FurtherProofs.SingularForms.ArcFrame

/-!
# Parallel frames near the singular set

A model connection on the complement of a link with an arc is flat near them, and its holonomy
around the link has order four.  So on the double cover which is branched along the link its adjoint
bundle has parallel frames near every point over the link and the arc.

## Main results

* `FurtherProofs.Orbifold.DoubleCover.isThin`: the link and the arc are thin in the double cover.
* `FurtherProofs.Orbifold.DoubleCover.exists_isAdjointFrameNear`: the frames.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter SingularInstanton
open GaugeAnalysis.HopfFlat (radialForm)
open FurtherProofs.InstantonKnot (IsThin isThin_of_cover exists_cover_singularSet
  IsAdjointFrameNear exists_isAdjointFrame_radialForm exists_isAdjointFrameNear_arc)

noncomputable section

namespace FurtherProofs.Orbifold.DoubleCover

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A : Form}
  {ζ : ℍ[ℝ] → ℂ}

/-- **The link and the arc are thin** in the double cover. -/
theorem isThin (hζ : IsDefiningFunction Γ ζ)
    (T : InstantonKnot.MetricFrame (𝓡 3) (DoubleCover hζ.simpleFunction) 3) :
    IsThin T {y | y.point ∈ Γ.complement}ᶜ := by
  obtain ⟨C, hC⟩ := exists_cover_singularSet Γ hζ
  have h1 : {y : DoubleCover hζ.simpleFunction | y.point ∈ Γ.complement}ᶜ =
      point ⁻¹' Γ.singularSet := by
    ext y
    simp [ArcLink.complement, y.norm_point]
  rw [h1]
  refine isThin_of_cover le_rfl contMDiff_pair injective_ambient
    (Γ.isClosed_singularSet.preimage contMDiff_point.continuous) (C := C) fun r hr => ?_
  obtain ⟨s, hs, hs'⟩ := hC r hr
  exact ⟨s, hs, fun y hy => hs' y.point y.root hy y.root_sq⟩

/-- The complement of the link and the arc is dense. -/
theorem dense_complement (hζ : IsDefiningFunction Γ ζ)
    (T : InstantonKnot.MetricFrame (𝓡 3) (DoubleCover hζ.simpleFunction) 3) :
    Dense {y : DoubleCover hζ.simpleFunction | y.point ∈ Γ.complement} := by
  simpa only [compl_compl] using (isThin hζ T).dense_compl

/-- **The complement of the link and the arc is locally connected** at each point. -/
theorem exists_isPreconnected_inter {hζ : IsDefiningFunction Γ ζ}
    (T : InstantonKnot.MetricFrame (𝓡 3) (DoubleCover hζ.simpleFunction) 3)
    (y : DoubleCover hζ.simpleFunction) {U : Set (DoubleCover hζ.simpleFunction)} (hU : U ∈ 𝓝 y) :
    ∃ O ∈ 𝓝 y, O ⊆ U ∧ IsPreconnected (O ∩ {z | z.point ∈ Γ.complement}) := by
  have : LocallyConnectedSpace (DoubleCover hζ.simpleFunction) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨O, hO, hOU⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 this y U hU
  refine ⟨O, hOU.1.mem_nhds hOU.2.1, hO, ?_⟩
  have := (isThin hζ T).isPreconnected_diff hOU.1 hOU.2.2.isPreconnected
  rwa [sdiff_compl] at this

/-- The cone over an open part of the sphere is open. -/
theorem isOpen_cone {U : Set ℍ[ℝ]} (hU : IsOpen U) :
    IsOpen {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ Metric.sphere 0 1 ∩ U} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hx0 : x ≠ 0 := by
    rintro rfl
    simpa using hx.1
  filter_upwards [(contDiffAt_inv_norm_smul hx0).continuousAt.preimage_mem_nhds
    (hU.mem_nhds hx.2), isOpen_ne.mem_nhds hx0] with y hy hy0
  exact ⟨mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hy0), hy⟩

private theorem mem_link_or_mem_arc {x : ℍ[ℝ]} (hx : x ∈ Γ.singularSet) :
    (∃ i t, x = toQuaternion (Γ.link i t)) ∨
      ∃ s ∈ Ioo (0 : ℝ) 1, x = toQuaternion (Γ.arcCoe s) := by
  obtain h | ⟨s, hs, rfl⟩ := hx
  · exact Or.inl h
  obtain ⟨i, j, u, v, -, h0, h1, -, -⟩ := Γ.exists_ends
  rcases hs.1.eq_or_lt with rfl | h2
  · exact Or.inl ⟨i, u, by rw [← h0]; rfl⟩
  rcases hs.2.eq_or_lt with rfl | h3
  · exact Or.inl ⟨j, v, by rw [← h1]; rfl⟩
  · exact Or.inr ⟨s, ⟨h2, h3⟩, rfl⟩

/-- **Frames near all points** of the link and the arc. -/
theorem exists_isAdjointFrameNear (hA : IsSingularModel Γ A) {hζ : IsDefiningFunction Γ ζ}
    (T : InstantonKnot.MetricFrame (𝓡 3) (DoubleCover hζ.simpleFunction) 3)
    {y : DoubleCover hζ.simpleFunction} (hy : y.point ∉ Γ.complement) :
    ∃ r, IsAdjointFrameNear (radialForm A) point {z | z.point ∈ Γ.complement} r y := by
  have hp := contMDiff_point (ζ := hζ.simpleFunction).continuous
  have h0 (z : DoubleCover hζ.simpleFunction) (hz : z.point ∉ Γ.complement) (h : z.root ≠ 0) :
      ∃ r, IsAdjointFrameNear (radialForm A) point {z | z.point ∈ Γ.complement} r z := by
    rcases mem_link_or_mem_arc (Γ := Γ) (not_not.1 fun h => hz ⟨z.norm_point, h⟩) with
      h1 | ⟨s, hs, h1⟩
    · exact (h (sq_eq_zero_iff.1 (z.root_sq.trans ((hζ.2.1 _ z.norm_point).2 h1)))).elim
    · obtain ⟨r, hr⟩ := exists_isAdjointFrameNear_arc hA hs
      rw [← h1] at hr
      refine ⟨fun w => r w.point, ?_⟩
      filter_upwards [hp.continuousAt.eventually hr] with w hw h2
      exact (hw (by simpa [w.norm_point] using h2)).comp hp.continuousAt
  by_cases h : y.root = 0
  · refine exists_isAdjointFrameNear_link hA hζ h (dense_complement hζ T)
      (fun z U hU => exists_isPreconnected_inter T z hU) ?_
    obtain ⟨hs, hre, ε, hε, hflat, -⟩ := hA
    have h1 : y.point ∈ Metric.thickening ε Γ.singularSet :=
      Metric.self_subset_thickening hε _ (not_not.1 fun h => hy ⟨y.norm_point, h⟩)
    filter_upwards [hp.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds h1)]
      with z hz h2
    by_cases h3 : z.point ∈ Γ.complement
    · have h4 : Γ.complement ∩ Metric.thickening ε Γ.singularSet =
          Metric.sphere 0 1 ∩ (Γ.singularSetᶜ ∩ Metric.thickening ε Γ.singularSet) := by
        rw [Γ.complement_eq_inter, inter_assoc, inter_left_comm]
      have h5 : IsOpen
          {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ Γ.complement ∩ Metric.thickening ε Γ.singularSet} := by
        rw [h4]
        exact isOpen_cone (Γ.isClosed_singularSet.isOpen_compl.inter Metric.isOpen_thickening)
      obtain ⟨r, hr⟩ := exists_isAdjointFrame_radialForm (p := point) h5
        (fun a => (hs a).mono fun x hx => hx.1) (fun a x hx => hre a x hx.1) hflat
        hp.continuousAt (x := z) (norm_ne_zero_iff.1 (by simp [z.norm_point]))
        (by simpa [z.norm_point] using ⟨h3, hz⟩)
      exact ⟨r, (hr.eventually hp).mono fun w hw _ => hw⟩
    · exact h0 z h3 h2
  · exact h0 y hy h

end FurtherProofs.Orbifold.DoubleCover
