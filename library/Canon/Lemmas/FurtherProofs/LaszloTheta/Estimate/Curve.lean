/-
Meromorphic functions on the surface of a marking, read on the upper half-plane.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.Uniformisation
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.LargeDegree
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# Meromorphic functions on the surface of a marking

Orders of functions on the surface are read on the upper half-plane, invariant functions on the
half-plane come from the surface, and a compact set of the half-plane covers a compact surface.

## Main results

* `LaszloLoops.IsUniformisation.order_apply`: the order of a function at the image of a point.
* `LaszloLoops.IsUniformisation.exists_isCompact`: a compact set that covers the surface.
-/

noncomputable section

open Set Filter Function
open scoped MatrixGroups Manifold ContDiff Topology
open FlatConnection UpperHalfPlane

namespace LaszloLoops.IsUniformisation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {g : ℕ}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {P : ℂ → X}

/-- In the chart at the image of a point the map is a coordinate there. -/
theorem analyticAt_chart (hP : IsUniformisation h P) (z : ℍ) :
    AnalyticAt ℂ (chartAt ℂ (P z) ∘ P) z ∧ deriv (chartAt ℂ (P z) ∘ P) z ≠ 0 := by
  obtain ⟨U, hU, hinj⟩ := hP.injOn z
  have hs : ∀ᶠ w in 𝓝 (z : ℂ), P w ∈ (chartAt ℂ (P z)).source :=
    (hP.mdifferentiableAt z).continuousAt.eventually_mem
      ((chartAt ℂ (P z)).open_source.mem_nhds (mem_chart_source ℂ _))
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hU hs)
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos))
  have hd : DifferentiableOn ℂ (chartAt ℂ (P z) ∘ P) V := fun w hw =>
    (MDifferentiableAt.comp (I' := 𝓘(ℂ)) w ((contMDiffAt_of_mem_maximalAtlas (n := ω)
      (IsManifold.chart_mem_maximalAtlas (P z)) (hV hw).1.2).mdifferentiableAt (by simp))
      (hP.mdifferentiableAt ⟨w, (hV hw).2⟩)).differentiableAt.differentiableWithinAt
  exact ⟨hd.analyticAt (hVo.mem_nhds hzV), StableMappingClass.Moduli.deriv_ne_zero_of_injOn hVo hd
    (fun a ha b hb hab => hinj (hV ha).1.1 (hV hb).1.1
      ((chartAt ℂ (P z)).injOn (hV ha).1.2 (hV hb).1.2 hab)) hzV⟩

omit [RiemannSurface X] in
/-- Near a point the composite with the map is read in the chart at the image. -/
theorem eventuallyEq_comp (hP : IsUniformisation h P) (f : X → ℂ) (z : ℍ) :
    (f ∘ (chartAt ℂ (P z)).symm) ∘ (chartAt ℂ (P z) ∘ P) =ᶠ[𝓝 (z : ℂ)] f ∘ P := by
  filter_upwards [(hP.mdifferentiableAt z).continuousAt.eventually_mem
    ((chartAt ℂ (P z)).open_source.mem_nhds (mem_chart_source ℂ _))] with w hw
  simp [(chartAt ℂ (P z)).left_inv hw]

/-- A function is meromorphic at the image of a point where its composite is at the point. -/
theorem meromorphicAt_apply (hP : IsUniformisation h P) (f : X → ℂ) (z : ℍ) :
    RiemannSurface.MeromorphicAt f (P z) ↔ MeromorphicAt (f ∘ P) z := by
  obtain ⟨ha, hd⟩ := hP.analyticAt_chart z
  refine (meromorphicAt_comp_iff_of_deriv_ne_zero ha hd).symm.trans ?_
  exact MeromorphicAt.meromorphicAt_congr
    ((hP.eventuallyEq_comp f z).filter_mono nhdsWithin_le_nhds)

/-- The order of a function at the image of a point is that of its composite at the point. -/
theorem order_apply (hP : IsUniformisation h P) (f : X → ℂ) (z : ℍ) :
    RiemannSurface.order f (P z) = meromorphicOrderAt (f ∘ P) z := by
  obtain ⟨ha, hd⟩ := hP.analyticAt_chart z
  refine (meromorphicOrderAt_comp_of_deriv_ne_zero ha hd).symm.trans ?_
  exact meromorphicOrderAt_congr ((hP.eventuallyEq_comp f z).filter_mono nhdsWithin_le_nhds)

/-- The image of a neighbourhood is a neighbourhood of the image. -/
theorem image_mem_nhds (hP : IsUniformisation h P) {z : ℍ} {U : Set ℂ} (hU : U ∈ 𝓝 (z : ℂ)) :
    P '' U ∈ 𝓝 (P z) := by
  obtain ⟨e, -, h0, -, hs⟩ := hP.exists_coordinate z
  have hc : Tendsto (fun s : ℂ => (z : ℂ) + s) (𝓝 0) (𝓝 z) := by
    simpa using (continuous_const_add (z : ℂ)).tendsto 0
  have h1 := image_mem_map (m := e.symm) (hc.eventually hU)
  rw [e.symm.map_nhds_eq h0, hs, add_zero] at h1
  refine mem_of_superset h1 ?_
  rintro _ ⟨s, hsU, rfl⟩
  exact ⟨_, hsU, (hs s).symm⟩

/-- **A compact set of the half-plane covers a compact surface.** -/
theorem exists_isCompact [CompactSpace X] (hP : IsUniformisation h P) :
    ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, 0 < z.im) ∧ ∀ x, ∃ z ∈ K, P z = x := by
  choose σ hσ using hP.surjective
  choose K hK hσK hKi using fun x => exists_compact_subset
    (isOpen_lt continuous_const Complex.continuous_im) (σ x).im_pos
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => P '' K x) fun x => by
    have := hP.image_mem_nhds (mem_interior_iff_mem_nhds.1 (hσK x))
    rwa [hσ] at this
  refine ⟨⋃ x ∈ t, K x, t.isCompact_biUnion fun x _ => hK x, fun z hz => ?_, fun x => ?_⟩
  · obtain ⟨x, -, hx⟩ := mem_iUnion₂.1 hz
    exact hKi x hx
  · obtain ⟨y, hy, z, hz, hzx⟩ := mem_iUnion₂.1 (ht.ge (mem_univ x))
    exact ⟨z, mem_biUnion hy hz, hzx⟩

end LaszloLoops.IsUniformisation
