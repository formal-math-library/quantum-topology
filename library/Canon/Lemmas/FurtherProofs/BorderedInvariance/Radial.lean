/-
The type A module for generic structures does not depend on the radius of the chart.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FurtherProofs.BorderedInvariance.RadialScale
import Canon.Lemmas.FurtherProofs.BorderedInvariance.ShrunkCount
import Canon.Lemmas.FurtherProofs.BorderedInvariance.SmallMoves

/-!
# The radius of the chart at the puncture

A structure that is split over a neighbourhood of the puncture in the chart is carried, by a
diffeomorphism that scales the neighbourhood along the rays, to one that is split over a small
neighbourhood.  So a diagram has the generic modules of the same diagram with a shrunk chart.

## Main results

* `FurtherProofs.BorderedGlue.nonempty_diagramEquiv_shrinkTo`: the radial identification.
* `FurtherProofs.BorderedGlue.HasGenericModule.of_shrinkTo`: the generic modules.
-/

open scoped Manifold
open Set Metric FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedMoves (endDisc endDisc_mono ray_iff_scaled)

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {W : PointedMatchedCircle k} {H : AnalyticBorderedDiagram W}

/-- The inverse of the chart at the puncture is a disc. -/
theorem isDisc_endChart (H : AnalyticBorderedDiagram W) : BP.IsDisc H.endChart.symm (ball 0 1) := by
  have hmd : H.endChart.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := H.endChart_spec.2.2.2
  rw [← H.endChart_spec.2.2.1]
  exact ⟨H.endChart.open_target, (contMDiffOn_endChart H).2, H.endChart.symm.injOn, fun z hz =>
    BP.det_mfderiv_pos_of_complex (hmd.mdifferentiableAt_symm hz) (hmd.symm.mfderiv_injective hz)⟩

/-- **The radial identification.**  The diagrams with the chart shrunk to two radii are identified
by a diffeomorphism that moves points along the rays. -/
theorem nonempty_diagramEquiv_shrinkTo {r s : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hr1 : r < 1)
    (hs : s ∈ Ioc (0 : ℝ) 1) (hsr : s * r ∈ Ioc (0 : ℝ) 1) :
    Nonempty (DiagramEquiv (shrinkTo H hr) (shrinkTo H hsr)) := by
  obtain ⟨Θ, hΘ, hray, hscale⟩ := exists_supportedFamily_scale (E := ℂ) hs hr.1.le hr1
  obtain ⟨F, hpos, hF, hfix⟩ :=
    BP.exists_diffeomorph_of_supportedFamily (isDisc_endChart H) subset_rfl hΘ
  have htgt := H.endChart_spec.2.2.1
  have hsrc : H.endChart.source = H.endChart.symm '' ball 0 1 := by
    rw [← htgt, H.endChart.symm_image_target_eq_source]
  have hcirc : ∀ C : Set H.Surface, Disjoint C H.endChart.source → F '' C = C := fun C hC =>
    (image_congr fun a ha => hfix a fun h => disjoint_left.1 hC ha (hsrc ▸ h)).trans (image_id _)
  have hin : ∀ z ∈ ball (0 : ℂ) r, F (H.endChart.symm z) = H.endChart.symm (s • z) := fun z hz => by
    rw [hF z (ball_subset_ball hr.2 hz), hscale z (mem_ball_zero_iff.1 hz).le]
  have hdisc : F '' endDisc H r = endDisc H (s * r) := by
    rw [endDisc, image_image, image_congr hin, ← image_image H.endChart.symm, image_smul,
      _root_.smul_ball hs.1.ne', smul_zero, Real.norm_of_nonneg hs.1.le]
    rfl
  have harc : ∀ i y, F y ∈ range (H.arc i) ↔ y ∈ range (H.arc i) := fun i y => by
    by_cases hy : y ∈ H.endChart.symm '' ball 0 1
    · obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨c, hc, hcz⟩ := hray 1 z
      have hcz1 : (c : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        rw [← Complex.real_smul, ← hcz]
        exact hΘ.mapsTo 1 hz
      rw [hF z hz, hcz, Complex.real_smul, H.arc_rays i _ hcz1, H.arc_rays i z hz, mul_eq_zero,
        or_iff_right (Complex.ofReal_ne_zero.2 hc.ne')]
      exact or_congr Iff.rfl (exists_congr fun q => and_congr_right fun _ =>
        (ray_iff_scaled hc z _).symm)
    · rw [hfix y hy]
  have himg : ∀ i, range (H.arc i) ⊆ F '' range (H.arc i) := fun i y hy =>
    ⟨F.symm y, (harc i _).1 (by rwa [F.apply_symm_apply]), F.apply_symm_apply y⟩
  refine ⟨{
    map := F
    positive := hpos
    angle_eq := rfl
    chart_image := ?_
    chart_eq := fun a ha => ?_
    alphaPerm := Equiv.refl _
    betaPerm := Equiv.refl _
    alpha_image := fun i => hcirc _ (H.circle_spec.2.1 i).2
    beta_image := fun j => hcirc _ (H.circle_spec.1 j).2
    arc_image := fun i => subset_antisymm (image_subset_iff.2 fun y hy => (harc i y).2 hy)
      (himg i) }⟩
  · rw [show (shrinkTo H hr).endChart.source = endDisc H r from H.shrunkChart_source hr,
      show (shrinkTo H hsr).endChart.source = endDisc H (s * r) from H.shrunkChart_source hsr]
    exact hdisc
  · obtain ⟨z, hz, rfl⟩ := (H.shrunkChart_source hr).subset ha
    show ((s * r : ℝ) : ℂ)⁻¹ * H.endChart (F (H.endChart.symm z)) =
      (r : ℂ)⁻¹ * H.endChart (H.endChart.symm z)
    have hz1 : z ∈ H.endChart.target := htgt ▸ ball_subset_ball hr.2 hz
    have hsz : s • z ∈ H.endChart.target := by
      rw [htgt, Complex.real_smul]
      exact AnalyticBorderedDiagram.mul_mem_ball hs (htgt ▸ hz1)
    rw [hin z hz, H.endChart.right_inv hz1, H.endChart.right_inv hsz, Complex.real_smul,
      Complex.ofReal_mul, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.2 hs.1.ne'), one_mul]

variable {M₀ : AInfinityModule (borderedDGA W)}

/-- The generic modules of a diagram with a shrunk chart, in terms of the diagram itself. -/
theorem hasGenericModule_shrinkTo_iff {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    HasGenericModule M₀ (shrinkTo H hs) ↔
      ∀ V, IsOpen V → H.puncture ∈ V → closure V ⊆ endDisc H s →
        ∃ G : Set (H.structuresSplitOver V), IsGδ G ∧ Dense G ∧
          ∀ J ∈ G, ∀ M, H.IsTypeAModule J.1 M → M.IsHomotopyEquivalent M₀ := by
  have hsrc : (shrinkTo H hs).endChart.source = endDisc H s := H.shrunkChart_source hs
  refine forall₃_congr fun V _ _ => ?_
  rw [hsrc]
  exact forall_congr' fun _ => exists_congr fun G => and_congr Iff.rfl <| and_congr Iff.rfl <|
    forall₂_congr fun J _ => forall_congr' fun M => imp_congr_left (isTypeAModule_shrinkTo_iff hs)

/-- The generic modules with a chart are those with a smaller one. -/
theorem HasGenericModule.shrinkTo_mono {s t : ℝ} {hs : s ∈ Ioc (0 : ℝ) 1}
    (h : HasGenericModule M₀ (shrinkTo H hs)) (ht : t ∈ Ioc (0 : ℝ) 1) (hts : t ≤ s) :
    HasGenericModule M₀ (shrinkTo H ht) :=
  (hasGenericModule_shrinkTo_iff ht).2 fun V hV hp hcl =>
    (hasGenericModule_shrinkTo_iff hs).1 h V hV hp (hcl.trans (endDisc_mono hts))

/-- **The radius of the chart.**  A diagram has the generic modules of the diagram with a shrunk
chart. -/
theorem HasGenericModule.of_shrinkTo {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (h : HasGenericModule M₀ (shrinkTo H hs)) : HasGenericModule M₀ H := fun V hV hp hcl => by
  obtain ⟨r, hr, hVr⟩ := exists_pos_lt_subset_ball one_pos
    (isClosed_closure.isCompact.image_of_continuousOn (H.endChart.continuousOn.mono hcl)).isClosed
    (image_subset_iff.2 fun a ha => H.endChart_spec.2.2.1 ▸ H.endChart.map_source (hcl ha))
  have hr' : r ∈ Ioc (0 : ℝ) 1 := Ioo_subset_Ioc_self hr
  have hVr' : closure V ⊆ endDisc H r := fun a ha =>
    ⟨_, hVr (mem_image_of_mem _ ha), H.endChart.left_inv (hcl ha)⟩
  have hsr : s * r ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hs.1 hr.1, mul_le_one₀ hs.2 hr.1.le hr.2.le⟩
  obtain ⟨e⟩ := nonempty_diagramEquiv_shrinkTo (H := H) hr' hr.2 hs hsr
  have h' := (h.shrinkTo_mono hsr (mul_le_of_le_one_right hs.1.le hr.2.le)).of_diagramEquiv e
  obtain ⟨G, hG, hGd, hP⟩ := h' V hV hp (hVr'.trans (H.shrunkChart_source hr').symm.subset)
  exact ⟨G, hG, hGd, fun J hJ M hM => hP J hJ M ((isTypeAModule_shrinkTo_iff hr').2 hM)⟩

end FurtherProofs.BorderedGlue

end
