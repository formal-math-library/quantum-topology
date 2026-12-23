/-
The complements of the families of circles in the capped surface of a bordered diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.ClosedCircles
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.BP.DiscCircles
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# The components of the complements

Off the lower circles the capped surface is connected.  Off the β-circles and the collar it has
the side of the diagram and that of the cap, and off the β-circles and a small circle about the
point on the side of the diagram a disc and the rest.  So with either family every component holds
one of the two points at which the surface is capped off.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.reach_closedLower`, `reach_closedUpper`,
  `reach_sideCircle`, `reach_closedLower_sideCircle`: the points in the components.
-/

open scoped Manifold ContDiff
open Set Metric Function Manifold3 BoundaryCoordinates HeegaardFloer BorderedFloer
  BorderedFloer.Gluing FloerAnalysis
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness.Nice (cap collar outer capSide)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

variable {H : AnalyticBorderedDiagram torusCircle} {ε : ℝ}

/-- The map of the small disc is a disc. -/
theorem isDisc_sideDisc (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) :
    BP.IsDisc (sideDisc H ε) (ball (0 : ℂ) 2) := by
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  have hz : ∀ z ∈ ball (0 : ℂ) 2, 3 / 4 + (ε : ℂ) * z ∈ closedBall (3 / 4 : ℂ) (2 * ε) :=
    fun z hz => by
      rw [mem_ball_zero_iff] at hz
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hε.1.le]
      nlinarith [hε.1]
  have hsrc : ∀ z ∈ ball (0 : ℂ) 2,
      3 / 4 + (ε : ℂ) * z ∈ ((right cap H).symm ≫ₕ H.endChart).target := fun z h =>
    ⟨mem_endChart_target H ((norm_mem_of_mem_closedBall hε (hz z h)).2.trans (by norm_num)),
      by simpa using Nice.outside_subset_source H (disc_notMem hε (hz z h))⟩
  have hRe := ConformalSewing.contMDiffOn_toRight_symm (c := endCoordinates cap) (i := 0)
    (d := endCoordinates H) (j := 0) |>.mdifferentiableOn (by simp)
  have hRe' := ConformalSewing.contMDiffOn_toRight (c := endCoordinates cap) (i := 0)
    (d := endCoordinates H) (j := 0) |>.mdifferentiableOn (by simp)
  have hm : ((right cap H).symm ≫ₕ H.endChart).MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    OpenPartialHomeomorph.MDifferentiable.trans
      (OpenPartialHomeomorph.MDifferentiable.symm (e := right cap H) ⟨hRe, hRe'⟩)
      ⟨H.endChart_spec.2.2.2.1, H.endChart_spec.2.2.2.2⟩
  have hs := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn
    (((right cap H).symm ≫ₕ H.endChart).open_target) hm.2
  have hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℂ => 3 / 4 + (ε : ℂ) * z :=
    fun z => (differentiableAt_id.const_mul _).const_add _ |>.mdifferentiableAt
  have hcomp : ∀ z ∈ ball (0 : ℂ) 2, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (sideDisc H ε) z :=
      fun z hzb => by
    rw [show sideDisc H ε = ((right cap H).symm ≫ₕ H.endChart).symm ∘
      fun z => 3 / 4 + (ε : ℂ) * z from rfl]
    exact (hm.mdifferentiableAt_symm (hsrc z hzb)).comp z (hc z)
  refine ⟨isOpen_ball, hs.comp ((contDiff_const.add
    (contDiff_const.mul contDiff_id)).contMDiff.contMDiffOn) hsrc, fun z hz' z' hz'' e => ?_,
    fun z hzb => BP.det_mfderiv_pos_of_complex (hcomp z hzb) ?_⟩
  · exact mul_left_cancel₀ hε0 (add_left_cancel
      (((right cap H).symm ≫ₕ H.endChart).symm.injOn (hsrc z hz') (hsrc z' hz'') e))
  · rw [show sideDisc H ε = ((right cap H).symm ≫ₕ H.endChart).symm ∘
      fun z => 3 / 4 + (ε : ℂ) * z from rfl,
      mfderiv_comp z (hm.mdifferentiableAt_symm (hsrc z hzb)) (hc z)]
    refine (hm.symm.mfderiv_injective (hsrc z hzb)).comp ?_
    have hd : fderiv ℂ (fun z : ℂ => 3 / 4 + (ε : ℂ) * z) z =
        (ε : ℂ) • ContinuousLinearMap.id ℂ ℂ :=
      ((hasFDerivAt_id z).const_mul _ |>.const_add _).fderiv
    have hinj : Injective (fderiv ℂ (fun z : ℂ => 3 / 4 + (ε : ℂ) * z) z) := fun u v huv => by
      rw [hd] at huv
      exact mul_left_cancel₀ hε0 huv
    rw [mfderiv_eq_fderiv]
    exact hinj

theorem sideDisc_zero : sideDisc H ε 0 = sidePoint H := by simp [sideDisc, sidePoint]

theorem image_sideDisc_ball (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) {r : ℝ} :
    sideDisc H ε '' ball 0 r = right cap H '' (H.endChart.symm '' ball (3 / 4) (ε * r)) := by
  rw [image_image]
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨3 / 4 + ε * z, ?_, rfl⟩
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hε.1.le]
    exact mul_lt_mul_of_pos_left hz hε.1
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z - 3 / 4) / ε, ?_, by
      simp [sideDisc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hε.1.ne')]⟩
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hε.1.le,
      div_lt_iff₀ hε.1, mul_comm]
    exact hz

theorem image_sideDisc_subset_outer (hε : ε ∈ Ioo (0 : ℝ) (1 / 16)) :
    sideDisc H ε '' ball 0 2 ⊆ outer H := by
  rw [image_sideDisc_ball hε, mul_comm]
  exact (image_mono (image_mono ball_subset_closedBall)).trans (smallDisc_subset_outer hε)

/-- Off the lower circles every component holds the point on the side of the cap. -/
theorem reach_closedLower {x : GluedSurface cap H} (hx : x ∉ ⋃ i, range (closedLower H i)) :
    gluedBasepoint cap H ∈ connectedComponentIn (⋃ i, range (closedLower H i))ᶜ x := by
  rw [iUnion_closedLower] at hx ⊢
  exact (isPreconnected_compl_lowerCircle cap H).1.subset_connectedComponentIn hx Subset.rfl
    (isPreconnected_compl_lowerCircle cap H).2

/-- The side of the cap is connected. -/
theorem isPreconnected_capSide : IsPreconnected (capSide H) := by
  have hd := dense_compl_iUnion_range
    (Diag.isCurveFamily_of_isSmoothEmbedding (closedLower_spec H).1 (closedLower_spec H).2)
  rw [iUnion_closedLower] at hd
  exact (Nice.isPreconnected_capSide_diff H).subset_closure sdiff_subset
    (hd.open_subset_closure_inter isOpen_capSide)

/-- The side of the diagram is connected off the β-circles. -/
theorem isPreconnected_outer_diff_beta :
    IsPreconnected (outer H \ right cap H '' H.betaSet) := by
  have hU : IsPreconnected ({H.puncture} ∪ H.betaSet)ᶜ := H.connected.2.isPreconnected
  have h : right cap H '' ((H.endChart.symm '' closedBall 0 (1 / 2))ᶜ \ H.betaSet) =
      outer H \ right cap H '' H.betaSet := by
    refine subset_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨y, ⟨hy, hyb⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, fun ⟨y', hy', e⟩ => hyb ?_⟩
      rwa [← (right cap H).injOn (Nice.outside_subset_source H (notMem_disc H
        (notMem_source_of_mem_betaSet H hy') (closedBall_subset_ball (by norm_num))))
        (Nice.outside_subset_source H hy) e]
    · obtain ⟨y, hy, rfl⟩ := hp.1
      exact ⟨y, ⟨hy, fun hyb => hp.2 ⟨y, hyb, rfl⟩⟩, rfl⟩
  rw [← h]
  exact (Nice.isPreconnected_outer H (betaSet_radial H) hU).image _
    ((right cap H).continuousOn.mono fun _ hy => Nice.outside_subset_source H hy.1)

/-- With the collar every component holds one of the two points. -/
theorem reach_closedUpper {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 16))
    (hd : Disjoint (H.endChart.symm '' closedBall (3 / 4) (2 * ε)) (H.alphaSet ∪ H.betaSet))
    {x : GluedSurface cap H} (hx : x ∉ ⋃ j, range (closedUpper H j)) :
    sidePoint H ∈ connectedComponentIn (⋃ j, range (closedUpper H j))ᶜ x ∨
      gluedBasepoint cap H ∈ connectedComponentIn (⋃ j, range (closedUpper H j))ᶜ x := by
  have hout : right cap H '' H.betaSet ⊆ outer H := image_subset_iff.2 fun y hy =>
    right_mem_outer_of_notMem H (notMem_source_of_mem_betaSet H hy)
  rw [iUnion_closedUpper] at hx ⊢
  by_cases hxo : x ∈ outer H
  · refine .inl (isPreconnected_outer_diff_beta.subset_connectedComponentIn
      (⟨hxo, fun h => hx (.inl h)⟩) (fun y hy => ?_) ⟨?_, ?_⟩)
    · rintro (h | ⟨u, rfl⟩)
      exacts [hy.2 h, Nice.collar_notMem_outer H u hy.1]
    · exact sideDisc_zero (ε := ε) (H := H) ▸
        image_sideDisc_subset_outer hε (mem_image_of_mem _ (mem_ball_self two_pos))
    · exact fun h => sidePoint_notMem_keptSet hε (right_image_betaSet_subset_keptSet hε hd h)
  · refine .inr (isPreconnected_capSide.subset_connectedComponentIn
      (fun h => h.elim hxo fun h => hx (.inr h)) (fun y hy => ?_) (Nice.gluedBasepoint_mem H).1)
    rintro (h | h)
    exacts [hy (.inl (hout h)), hy (.inr h)]

variable (hε : ε ∈ Ioo (0 : ℝ) (1 / 16))
include hε

/-- A connected set around the small disc falls into the disc and a connected rest. -/
theorem reach_of_sideCircle {U : Set (GluedSurface cap H)} (hU : IsPreconnected U)
    (hsub : sideDisc H ε '' ball 0 2 ⊆ U) {z : GluedSurface cap H} (hz : z ∈ U)
    (hzc : z ∈ capSide H) {x : GluedSurface cap H} (hxU : x ∈ U)
    (hx : x ∉ sideDisc H ε '' sphere 0 1) :
    sidePoint H ∈ connectedComponentIn (U \ sideDisc H ε '' sphere 0 1) x ∨
      z ∈ connectedComponentIn (U \ sideDisc H ε '' sphere 0 1) x := by
  have hψ := isDisc_sideDisc (H := H) hε
  have hb : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  by_cases hxd : x ∈ sideDisc H ε '' closedBall 0 1
  · obtain ⟨w, hw, rfl⟩ := hxd
    refine .inl ((((convex_ball (0 : ℂ) 1).isPreconnected.image _ (hψ.contMDiffOn.continuousOn.mono
      (ball_subset_closedBall.trans hb))).subset_connectedComponentIn
        (mem_image_of_mem _ ?_) ?_) (sideDisc_zero (H := H) ▸
          mem_image_of_mem _ (mem_ball_self one_pos)))
    · exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun e =>
        hx ⟨w, mem_sphere_zero_iff_norm.2 e, rfl⟩)
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨hsub (mem_image_of_mem _ (hb (ball_subset_closedBall hv))), fun ⟨v', hv', e⟩ => ?_⟩
      rw [hψ.injOn (hb (sphere_subset_closedBall hv')) (hb (ball_subset_closedBall hv)) e] at hv'
      exact (mem_ball_zero_iff.1 hv).ne (mem_sphere_zero_iff_norm.1 hv')
  · refine .inr ((hψ.isPreconnected_diff_image_closedBall zero_le_one one_lt_two Subset.rfl hU
      hsub).subset_connectedComponentIn ⟨hxU, hxd⟩
      (sdiff_subset_sdiff_right (image_mono sphere_subset_closedBall)) ⟨hz, fun h => ?_⟩)
    exact hzc (.inl (image_sideDisc_subset_outer hε (image_mono hb h)))

variable (hd : Disjoint (H.endChart.symm '' closedBall (3 / 4) (2 * ε)) (H.alphaSet ∪ H.betaSet))
include hd

theorem image_sideDisc_subset_compl :
    sideDisc H ε '' ball 0 2 ⊆
      (circleSet (lowerCircle cap H) ∪ right cap H '' H.betaSet)ᶜ := by
  rw [image_sideDisc_ball hε, mul_comm]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ h
  have hz' := ball_subset_closedBall hz
  rcases h with h | ⟨y, hy, he⟩
  · exact disjoint_left.1 hd ⟨z, hz', rfl⟩ (.inl ((right_mem_lower_iff cap H fun h =>
      disc_notMem hε hz' (image_mono ball_subset_closedBall h)).1 h))
  · exact disjoint_left.1 hd ⟨z, hz', ((right cap H).injOn
      (Nice.outside_subset_source H (notMem_disc H (notMem_source_of_mem_betaSet H hy)
        (closedBall_subset_ball (by norm_num))))
      (Nice.outside_subset_source H (disc_notMem hε hz')) he).symm⟩ (.inr hy)

/-- With the small circle every component of the complement of the β-circles holds one of the
two points. -/
theorem reach_sideCircle {x : GluedSurface cap H}
    (hx : x ∉ right cap H '' H.betaSet ∪ sideDisc H ε '' sphere 0 1) :
    sidePoint H ∈ connectedComponentIn
        (right cap H '' H.betaSet ∪ sideDisc H ε '' sphere 0 1)ᶜ x ∨
      gluedBasepoint cap H ∈ connectedComponentIn
        (right cap H '' H.betaSet ∪ sideDisc H ε '' sphere 0 1)ᶜ x := by
  obtain ⟨hconn, hwu⟩ := isPreconnected_compl_upperCircle cap H
  have hsub : right cap H '' H.betaSet ⊆ circleSet (upperCircle cap H) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨.inr j, s, rfl⟩
  have hdense : Dense (circleSet (upperCircle cap H))ᶜ := by
    have h := dense_compl_iUnion_range (Diag.isCurveFamily_of_isSmoothEmbedding
      (c := fun i => upperCircle cap H (finSumFinEquiv.symm i))
      (fun i => (upperCircle_spec cap H).1 _)
      ((upperCircle_spec cap H).2.comp_of_injective finSumFinEquiv.symm.injective))
    rwa [(finSumFinEquiv.symm.surjective).iUnion_comp fun i => range (upperCircle cap H i)] at h
  have hU : IsPreconnected (right cap H '' H.betaSet)ᶜ :=
    hconn.subset_closure (compl_subset_compl.2 hsub) (by
      rw [hdense.closure_eq]; exact subset_univ _)
  rw [compl_union, ← sdiff_eq]
  rw [mem_union, not_or] at hx
  refine reach_of_sideCircle hε hU
    ((image_sideDisc_subset_compl hε hd).trans (compl_subset_compl.2 subset_union_right))
    (fun h => hwu (hsub h)) (Nice.gluedBasepoint_mem H).1 hx.1 hx.2

/-- With the small circle every component of the complement of the lower circles holds one of
the two points. -/
theorem reach_closedLower_sideCircle {x : GluedSurface cap H}
    (hx : x ∉ (⋃ i, range (closedLower H i)) ∪ sideDisc H ε '' sphere 0 1) :
    sidePoint H ∈ connectedComponentIn
        ((⋃ i, range (closedLower H i)) ∪ sideDisc H ε '' sphere 0 1)ᶜ x ∨
      gluedBasepoint cap H ∈ connectedComponentIn
        ((⋃ i, range (closedLower H i)) ∪ sideDisc H ε '' sphere 0 1)ᶜ x := by
  rw [iUnion_closedLower] at hx ⊢
  obtain ⟨hconn, hwl⟩ := isPreconnected_compl_lowerCircle cap H
  rw [compl_union, ← sdiff_eq]
  rw [mem_union, not_or] at hx
  exact reach_of_sideCircle hε hconn
    ((image_sideDisc_subset_compl hε hd).trans (compl_subset_compl.2 subset_union_left))
    hwl (Nice.gluedBasepoint_mem H).1 hx.1 hx.2

end FloerTheory.BorderedUniqueness.Extend

end
