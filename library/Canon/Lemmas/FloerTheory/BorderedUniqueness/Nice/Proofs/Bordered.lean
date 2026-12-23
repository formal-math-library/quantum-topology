/-
The bordered diagram of a stage.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Admissibility
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Side
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.Based

/-!
# The bordered diagram of a stage

The free circles of a stage are circles of the diagram outside the closed disc of radius `1/2`.
They are β-circles of a bordered diagram whose chart is shrunk to that disc, and the map onto the
side of the diagram carries its curves to those of the stage.

## Main definitions

* `FloerTheory.BorderedUniqueness.Nice.IsFreeSystem.bordered`: the diagram.

## Main results

* `FloerTheory.BorderedUniqueness.Nice.IsBased.exists_sideRadius`: a radius below the free circles.
* `FloerTheory.BorderedUniqueness.Nice.IsFreeSystem.sideMap_mem_upper_iff`: the curves correspond.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric Function HeegaardFloer Manifold3 BoundaryCoordinates
open BorderedFloer BorderedFloer.Gluing BorderedFloer.AnalyticDiagramTest

noncomputable section

namespace FloerTheory.BorderedUniqueness.Nice

attribute [local implicit_reducible] cappedFrame

variable {H : AnalyticBorderedDiagram torusCircle} {T : Type*} [TopologicalSpace T]
  {b : Fin H.genus → Circle → Capped H} {Θ : C(outer H, T)} {ρ : ℝ}

/-- The free circles as circles of the diagram. -/
def pulled (b : Fin H.genus → Circle → Capped H) (j : Fin H.genus) : Circle → H.Surface :=
  (right cap H).symm ∘ b j

namespace IsFreeSystem

variable (hb : IsFreeSystem b Θ)
include hb

/-- A free circle is the image of its pulled circle, which is outside the closed disc. -/
theorem pulled_spec (j : Fin H.genus) (t : Circle) :
    pulled b j t ∈ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ ∧
      pulled b j t ∈ (right cap H).source ∧ right cap H (pulled b j t) = b j t := by
  obtain ⟨y, hy, he⟩ := hb.mem_outer j t
  have hys := outside_subset_source H hy
  have h : pulled b j t = y := by
    show (right cap H).symm (b j t) = y
    rw [← he, (right cap H).left_inv hys]
  exact ⟨h ▸ hy, h ▸ hys, h ▸ he⟩

/-- The pulled circles are disjoint smooth circles off the disc of radius `1/2`. -/
theorem pulled_circles :
    (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (pulled b j) ∧
        Disjoint (range (pulled b j)) (H.endChart.symm '' ball 0 (1 / 2))) ∧
      Pairwise fun j j' => Disjoint (range (pulled b j)) (range (pulled b j')) := by
  refine ⟨fun j => ⟨?_, Set.disjoint_left.2 ?_⟩, fun j j' hjj => Set.disjoint_left.2 ?_⟩
  · have hs : ∀ t, b j t ∈ (right cap H).symm.source := fun t => by
      rw [← (hb.pulled_spec j t).2.2]
      exact (right cap H).map_source (hb.pulled_spec j t).2.1
    refine FloerAnalysis.Stab.isSmoothEmbedding_comp_piece (right cap H).symm
      ConformalSewing.contMDiffOn_toRight hs (hb.isSmoothEmbedding j).isEmbedding.injective
      ((hb.isSmoothEmbedding j).comp_circleExp (by simp)).1 fun t => ?_
    obtain ⟨a, ha, hm⟩ := exists_mul_velocity_comp (right cap H).symm
      (ConformalSewing.contMDiffOn_toRight.mdifferentiableOn (by simp))
      (ConformalSewing.contMDiffOn_toRight_symm.mdifferentiableOn (by simp)) (hs t)
    rw [hm _ t rfl ((hb.isSmoothEmbedding j).contMDiff t)]
    exact mul_ne_zero ha (DomainFiniteness.velocity_ne_zero (hb.isSmoothEmbedding j) t)
  · rintro _ ⟨t, rfl⟩ h
    exact (hb.pulled_spec j t).1 (image_mono ball_subset_closedBall h)
  · rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    refine Set.disjoint_left.1 (hb.disjoint hjj) (mem_range_self t) ⟨t', ?_⟩
    rw [← (hb.pulled_spec j' t').2.2, ht', (hb.pulled_spec j t).2.2]

/-- At a common point the velocities of a free circle and of a curve in the second piece are
those in the diagram times one number. -/
theorem exists_velocity_pulled (j : Fin H.genus) (t : Circle) :
    ∃ a : ℂ, a ≠ 0 ∧ velocity (b j) t = a * velocity (pulled b j) t ∧
      ∀ (c : Circle → H.Surface) (s : Circle), c s = pulled b j t →
        ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s → velocity (right cap H ∘ c) s = a * velocity c s := by
  obtain ⟨a, ha, hm⟩ := exists_mul_velocity_comp (right cap H)
    (ConformalSewing.contMDiffOn_toRight_symm.mdifferentiableOn (by simp))
    (ConformalSewing.contMDiffOn_toRight.mdifferentiableOn (by simp)) (hb.pulled_spec j t).2.1
  refine ⟨a, ha, ?_, hm⟩
  rw [← hm _ t rfl ((hb.pulled_circles.1 j).1.contMDiff t)]
  exact congrArg (velocity · t) (funext fun u => (hb.pulled_spec j u).2.2.symm)

/-- The pulled circles cross the α-circles and the arcs. -/
theorem pulled_crosses :
    (∀ i j s t, H.alpha i s = pulled b j t →
        (conj (velocity (H.alpha i) s) * velocity (pulled b j) t).im ≠ 0) ∧
      ∀ i j s t, H.arc i s = pulled b j t →
        (conj (velocity (H.arc i) s) * velocity (pulled b j) t).im ≠ 0 := by
  have hfactor : ∀ a u v : ℂ, conj (a * u) * (a * v) =
      ((Complex.normSq a : ℝ) : ℂ) * (conj u * v) := fun a u v => by
    rw [Complex.normSq_eq_conj_mul_self, map_mul]; ring
  refine ⟨fun i j s t h => ?_, fun i j u t h => ?_⟩
  · obtain ⟨a, -, hbv, hm⟩ := hb.exists_velocity_pulled j t
    have hc := hb.crosses (.inl (.inr i)) j s t
      ((congrArg (right cap H) h).trans (hb.pulled_spec j t).2.2)
    have hl : velocity (lowerCircle cap H (.inl (.inr i))) s = a * velocity (H.alpha i) s :=
      hm _ s h ((H.circle_spec.2.1 i).1.contMDiff s)
    rw [hl, hbv, hfactor, Complex.im_ofReal_mul] at hc
    exact right_ne_zero_of_mul hc
  obtain ⟨a, ha, hbv, hm⟩ := hb.exists_velocity_pulled j t
  obtain ⟨hout, hsrc, hright⟩ := hb.pulled_spec j t
  have hu : u ≠ 1 := fun e => hout (by
    rw [← h, e, (H.arc_spec.1 i).2.1]
    exact image_mono ball_subset_closedBall (puncture_mem H (by norm_num)))
  obtain ⟨hsm, hv⟩ := (H.arc_spec.1 i).2.2.1 u hu
  have hb2 : pulled b j t ∉ H.endChart.symm '' ball 0 (1 / 2) :=
    fun h' => hout (image_mono ball_subset_closedBall h')
  obtain ⟨s, hs⟩ : b j t ∈ range (gluedArcCircle cap H i) := by
    rw [range_gluedArcCircle, ← hright]
    exact (mem_gluedArc_iff cap H i _).2 (.inr (.inl ⟨_, ⟨⟨u, h⟩, hb2⟩, rfl⟩))
  have hemb := (lowerCircle_spec cap H).1 (.inr i)
  have hcomp : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (right cap H ∘ H.arc i) u :=
    ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn (right cap H).open_source
      (ConformalSewing.contMDiffOn_toRight_symm.mdifferentiableOn (by simp))).contMDiffAt
        ((right cap H).open_source.mem_nhds (h ▸ hsrc))).comp u hsm
  -- near the crossing the image of the arc runs on the lower circle
  have hnear : ∀ᶠ w in 𝓝 u, right cap H (H.arc i w) ∈ range (lowerCircle cap H (.inr i)) := by
    filter_upwards [(H.arc_spec.1 i).1.continuous.continuousAt.preimage_mem_nhds
      ((isClosed_disc H (show (1 / 2 : ℝ) < 1 by norm_num)).isOpen_compl.mem_nhds
        (show H.arc i u ∈ _ from h ▸ hout))] with w hw
    show _ ∈ range (gluedArcCircle cap H i)
    rw [range_gluedArcCircle]
    exact (mem_gluedArc_iff cap H i _).2 (.inr (.inl
      ⟨_, ⟨mem_range_self w, fun h' => hw (image_mono ball_subset_closedBall h')⟩, rfl⟩))
  obtain ⟨r, hr⟩ := exists_real_mul_velocity hemb.isEmbedding (hemb.contMDiff s)
    (DomainFiniteness.velocity_ne_zero hemb s) hcomp
    ((congrArg (right cap H) h).trans (hright.trans hs.symm)) hnear
  have hc := hb.crosses (.inr i) j s t hs
  rw [hm _ u h hsm] at hr
  have hr0 : r ≠ 0 := fun h0 => mul_ne_zero ha hv (by rw [hr, h0, Complex.ofReal_zero, zero_mul])
  intro him
  have key : (conj (a * velocity (H.arc i) u) * velocity (b j) t).im = 0 := by
    rw [hbv, hfactor, Complex.im_ofReal_mul, him, mul_zero]
  rw [hr, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul] at key
  exact hc ((mul_eq_zero.1 key).resolve_left hr0)

/-- The side map carries the pulled circles to the free circles, if they are outside the radius
up to which it moves points. -/
theorem sideMap_mem_upper_iff {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) 1)
    (hout : ∀ j t, pulled b j t ∉ H.endChart.symm '' closedBall 0 r) {k : ℕ}
    (w : Fin k → Capped H) {x : H.Surface} (hx : x ≠ H.puncture) :
    sideMap H hr x ∈ (stageSystem b w).betaUnion ↔ x ∈ ⋃ j, range (pulled b j) := by
  have hfix : ∀ j t, sideMap H hr (pulled b j t) = b j t := fun j t => by
    rw [sideMap_apply,
      shift_of_notMem H hr.1 fun h => hout j t (image_mono ball_subset_closedBall h)]
    exact (hb.pulled_spec j t).2.2
  have hne : ∀ j t, pulled b j t ≠ H.puncture := fun j t h => (hb.pulled_spec j t).1
    (h ▸ image_mono ball_subset_closedBall (puncture_mem H (by norm_num)))
  rw [betaUnion_stageSystem]
  constructor
  · rintro (⟨u, hu⟩ | hu)
    · exact absurd (hu ▸ (sideMap H hr).map_source hx) (collar_notMem_outer H u)
    · obtain ⟨j, t, ht⟩ := mem_iUnion.1 hu
      exact mem_iUnion.2 ⟨j, t, (sideMap H hr).injOn (hne j t) hx ((hfix j t).trans ht)⟩
  · intro hx'
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx'
    exact .inr (mem_iUnion.2 ⟨j, t, (hfix j t).symm⟩)

/-- Off the pulled circles the punctured surface is connected, if a radius is below them. -/
theorem pulled_connected {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) 1)
    (hout : ∀ j t, pulled b j t ∉ H.endChart.symm '' closedBall 0 r) :
    IsConnected ({H.puncture} ∪ ⋃ j, range (pulled b j))ᶜ := by
  have h : (sideMap H hr).symm '' (outer H \ ⋃ j, range (b j)) =
      ({H.puncture} ∪ ⋃ j, range (pulled b j))ᶜ := by
    let w : Fin 0 → Capped H := Fin.elim0
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hzb⟩, rfl⟩ (hx | hx)
      · exact (sideMap H hr).map_target hz hx
      · rw [← hb.sideMap_mem_upper_iff hr hout w ((sideMap H hr).map_target hz),
          (sideMap H hr).right_inv hz, betaUnion_stageSystem] at hx
        rcases hx with ⟨u, hu⟩ | hx
        exacts [collar_notMem_outer H u (hu ▸ hz), hzb hx]
    · intro hx
      have hxp : x ≠ H.puncture := fun h => hx (.inl h)
      refine ⟨sideMap H hr x, ⟨(sideMap H hr).map_source hxp, fun hu => hx (.inr ?_)⟩,
        (sideMap H hr).left_inv hxp⟩
      rw [← hb.sideMap_mem_upper_iff hr hout w hxp, betaUnion_stageSystem]
      exact .inr hu
  refine ⟨?_, h ▸ hb.isPreconnected.image _ ((sideMap H hr).continuousOn_symm.mono sdiff_subset)⟩
  refine ⟨H.endChart.symm (((r / 2 : ℝ) : ℂ) * 1), fun hx => ?_⟩
  have htg := mem_endChart_target H (z := ((r / 2 : ℝ) : ℂ) * 1) (by
    rw [mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
    linarith [hr.2])
  rcases hx with hx | hx
  · have h0 := congrArg H.endChart hx
    rw [H.endChart.right_inv htg, H.endChart_spec.2.1, mul_one, Complex.ofReal_eq_zero] at h0
    linarith [hr.1]
  · obtain ⟨j, t, ht⟩ := mem_iUnion.1 hx
    exact hout j t ⟨_, mem_closedBall_zero_iff.2 (by
      rw [mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
      linarith [hr.1]), ht.symm⟩

omit hb in
/-- A radius above `1/2` below a compact set outside the closed disc. -/
theorem exists_radius_of_isCompact {K : Set H.Surface} (hK : IsCompact K)
    (hd : Disjoint K (H.endChart.symm '' closedBall 0 (1 / 2))) :
    ∃ r ∈ Ioo (1 / 2 : ℝ) 1, Disjoint K (H.endChart.symm '' closedBall 0 r) := by
  have hopen : IsOpen (ball (0 : ℂ) 1 ∩ H.endChart.symm ⁻¹' Kᶜ) := by
    have h := H.endChart.symm.isOpen_inter_preimage hK.isClosed.isOpen_compl
    rwa [H.endChart.symm_source, H.endChart_spec.2.2.1] at h
  obtain ⟨δ, hδ, hδs⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_cthickening_subset_open
    hopen fun z hz => ⟨closedBall_subset_ball (by norm_num) hz,
      fun hzK => Set.disjoint_left.1 hd hzK ⟨z, hz, rfl⟩⟩
  refine ⟨min (3 / 4) (1 / 2 + δ), ⟨lt_min (by norm_num) (by linarith),
    (min_le_left _ _).trans_lt (by norm_num)⟩, Set.disjoint_left.2 ?_⟩
  rintro _ hxK ⟨z, hz, rfl⟩
  refine (hδs ?_).2 hxK
  rw [cthickening_closedBall hδ.le (by norm_num)]
  rw [mem_closedBall_zero_iff] at hz ⊢
  linarith [hz.trans (min_le_right _ _)]

/-- A radius above `1/2` below all free circles. -/
theorem exists_sideRadius :
    ∃ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ j t, pulled b j t ∉ H.endChart.symm '' closedBall 0 r := by
  obtain ⟨r, hr, hd⟩ := exists_radius_of_isCompact (H := H)
    (isCompact_iUnion fun j => isCompact_range (hb.pulled_circles.1 j).1.isEmbedding.continuous)
    (Set.disjoint_left.2 fun x hx => by
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      exact (hb.pulled_spec j t).1)
  exact ⟨r, hr, fun j t => Set.disjoint_left.1 hd (mem_iUnion.2 ⟨j, mem_range_self t⟩)⟩

/-- **The bordered diagram of a stage**: the free circles, with the chart shrunk to the disc of
radius `1/2`. -/
def bordered : AnalyticBorderedDiagram torusCircle :=
  H.withBeta (r := 1 / 2) ⟨by norm_num, by norm_num⟩ (pulled b) hb.pulled_circles
    hb.pulled_crosses
    (hb.pulled_connected hb.exists_sideRadius.choose_spec.1 hb.exists_sideRadius.choose_spec.2)

end IsFreeSystem

end FloerTheory.BorderedUniqueness.Nice
