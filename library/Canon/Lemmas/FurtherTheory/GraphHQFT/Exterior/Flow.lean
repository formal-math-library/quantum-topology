/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns
import Canon.Lemmas.FurtherTheory.GraphHQFT.Exterior.BodyChart
import Canon.Lemmas.Manifold.OutwardFlow

/-!
# A flow out of the body of a ribbon graph

A flow of the manifold around a ribbon graph, which preserves the boundary, carries the body of the
graph into its interior at negative times.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_flow`
-/

open Set Filter Topology Manifold RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box)
open FurtherTheorems.GraphHQFT (ThickChart nonempty_thickChart within_empty box_subset_within)
open scoped ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W}

variable {W' : HQFT.Cobordism.{0} 2} {j : W.W → W'.W}

/-- A thick box, followed by a smooth map with injective differentials, in a chart. -/
theorem IsThick.contDiffWithinAt_comp (hf : IsThick W F f)
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hi : ∀ w, Function.Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w)) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ box) :
    ContDiffWithinAt ℝ 1 (extChartAt (𝓡∂ (2 + 1)) (j (f y)) ∘ j ∘ f) (within F) y ∧
      Function.Injective
        (fderivWithin ℝ (extChartAt (𝓡∂ (2 + 1)) (j (f y)) ∘ j ∘ f) (within F) y) := by
  obtain ⟨U, hU, hbU, hs, -, hd⟩ := hf
  have hyU : y ∈ U ∩ within F := ⟨hbU hy, box_subset_within F hy⟩
  have hs : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f (within F) y :=
    (hs y hyU).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hyU.1)) self_mem_nhdsWithin)
  have hjs := (hj (f y)).comp_contMDiffWithinAt y hs
  have hjd : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j ∘ f) (within F) y) := by
    rw [mfderiv_comp_mfderivWithin y (hj.mdifferentiableAt (by simp))
      (hs.mdifferentiableWithinAt (by simp)) (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (uniqueDiffOn_convex (convex_within F) ⟨_, centre_mem_interior_within⟩ y hyU.2))]
    exact (hi _).comp (hd y hyU).1
  constructor
  · have := (contMDiffWithinAt_iff.1 hjs).2
    simp only [mfld_simps] at this
    exact this.of_le (by simp)
  · rw [(hjs.mdifferentiableWithinAt (by simp)).mfderivWithin] at hjd
    simp only [mfld_simps] at hjd
    exact hjd

/-- Vectors that point out of a set in the coordinates of a thick box do so in the charts of every
manifold into which the box is mapped smoothly. -/
theorem pointsOut_comp_of_isThick (hf : IsThick W F f) (C : ThickChart F f)
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hi : ∀ w, Function.Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w)) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ box) {B : Set W.W} {v : ℝ × ℝ × ℝ} (h : PointsOut C.inv B (f y) v) :
    PointsOut (extChartAt (𝓡∂ (2 + 1)) (j (f y)) ∘ j) B (f y)
      (fderivWithin ℝ (extChartAt (𝓡∂ (2 + 1)) (j (f y)) ∘ j ∘ f) (within F) y v) := by
  obtain ⟨hs, hd⟩ := hf.contDiffWithinAt_comp hj hi hy
  have hyC : y ∈ C.dom ∩ within F := ⟨C.box_subset hy, box_subset_within F hy⟩
  refine h.map (C.inv_apply y hyC) (convex_within F)
    (uniqueDiffOn_convex (convex_within F) ⟨_, centre_mem_interior_within⟩ y hyC.2) hs hd
    (C.continuousOn_inv.continuousAt (C.isOpen_image.mem_nhds (mem_image_of_mem f hyC))) ?_
  filter_upwards [C.isOpen_image.mem_nhds (mem_image_of_mem f hyC)] with q hq
  obtain ⟨z, hz, rfl⟩ := hq
  rw [C.inv_apply z hz]
  exact ⟨hz.2, rfl⟩

/-- Such a vector is the velocity of a line at constant height in the box. -/
theorem hasDerivAt_comp_of_isThick (hf : IsThick W F f)
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hi : ∀ w, Function.Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w)) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ box) {v : ℝ × ℝ × ℝ} (hv : v.2.1 = 0) :
    HasDerivAt (fun t : ℝ => extChartAt (𝓡∂ (2 + 1)) (j (f y)) (j (f (y + t • v))))
      (fderivWithin ℝ (extChartAt (𝓡∂ (2 + 1)) (j (f y)) ∘ j ∘ f) (within F) y v) 0 := by
  have h := ((hf.contDiffWithinAt_comp hj hi hy).1.differentiableWithinAt
    one_ne_zero).hasFDerivWithinAt
  have hg : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    rwa [one_smul] at this
  set φ := extChartAt (𝓡∂ (2 + 1)) (j (f y))
  generalize fderivWithin ℝ (φ ∘ j ∘ f) (within F) y = L at h ⊢
  clear_value φ
  rw [show y = y + (0 : ℝ) • v by simp] at h
  refine h.comp_hasDerivAt 0 hg (Eventually.of_forall fun t => ?_)
  have hy' := box_subset_within F hy
  rw [within, mem_ofPred_eq] at hy' ⊢
  simpa [hv] using hy'

/-- Vectors that point out of a set in the coordinates of a thick box do so in the manifold.  At a
boundary point they are tangent to the boundary if they are so in the box. -/
theorem exists_pointsOut_of_isThick (hf : IsThick W F f) (C : ThickChart F f) {B : Set W.W}
    {y : ℝ × ℝ × ℝ} (hy : y ∈ box) {v : ℝ × ℝ × ℝ} (h : PointsOut C.inv B (f y) v)
    (hv : f y ∈ (𝓡∂ (2 + 1)).boundary W.W → v.2.1 = 0) :
    ∃ u : EuclideanSpace ℝ (Fin (2 + 1)), ((𝓡∂ (2 + 1)).IsBoundaryPoint (f y) → u 0 = 0) ∧
      PointsOut (extChartAt (𝓡∂ (2 + 1)) (f y)) B (f y) u := by
  have hid : ∀ w : W.W, Function.Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) id w) := fun w => by
    rw [mfderiv_id]
    exact Function.injective_id
  refine ⟨_, fun hb => ?_, pointsOut_comp_of_isThick hf C contMDiff_id hid hy h⟩
  have hyC : y ∈ C.dom ∩ within F := ⟨C.box_subset hy, box_subset_within F hy⟩
  have h₁ := (EuclideanSpace.proj (0 : Fin (2 + 1)) :
    EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_comp_of_isThick hf contMDiff_id hid hy (hv hb))
  refine h₁.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
  -- the line stays in the boundary
  obtain ⟨i, hi, hyi⟩ := (C.mem_boundary y hyC).1 hb
  have hg : Continuous fun t : ℝ => y + t • v := by fun_prop
  have hd : ∀ᶠ t : ℝ in 𝓝 0, y + t • v ∈ C.dom ∩ within F := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds
      (C.isOpen_dom.mem_nhds (by simpa using hyC.1))] with t ht
    have hy' := hyC.2
    rw [within, mem_ofPred_eq] at hy'
    exact ⟨ht, by simpa [within, hv hb] using hy'⟩
  have hg₁ : Tendsto (fun t : ℝ => f (y + t • v)) (𝓝 0) (𝓝 (f y)) :=
    (C.continuousOn y hyC).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨by simpa using hg.tendsto 0, hd⟩)
  filter_upwards [hd, hg₁.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ (2 + 1)) (f y))]
    with t h h'
  exact (isBoundaryPoint_iff_extChartAt_apply_zero h').1
    ((C.mem_boundary _ h).2 ⟨i, hi, by simpa [hv hb] using hyi⟩)

namespace RibbonGraph

variable (Γ : RibbonGraph W)

/-- In the coordinates of a coupon some vector points out of the body. -/
theorem exists_pointsOut_coupon (c : Fin Γ.coupons) (C : ThickChart ∅ (Γ.coupon c))
    {y₀ : ℝ × ℝ × ℝ} (hy₀ : y₀ ∈ box) : ∃ v, PointsOut C.inv Γ.body (Γ.coupon c y₀) v := by
  obtain ⟨N, hN, hNC, hyN, hbody⟩ := Γ.exists_body_eq_coupon c C hy₀
  obtain ⟨T, hT, x, hx, hxT, hTN⟩ := exists_convex_eq_portRay hy₀ fun y hy => (hbody y hy).2
  have hsub : N ∩ within ∅ ⊆ C.dom ∩ within ∅ := inter_subset_inter_left _ hNC
  exact ⟨_, pointsOut_of_convex
    (K := N ∩ within ∅) (P := fun b : Bool => cond b box T)
    (C.isOpen_image_of_subset hN hNC) (C.continuousOn_inv.mono (image_mono hsub))
    (fun y hy => C.inv_apply y (hsub hy))
    (Bool.forall_bool.2 ⟨hT, (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))⟩)
    (Bool.forall_bool.2 ⟨hxT, hx⟩)
    (fun y hy => by simp [(hbody y hy.1).1.trans (hTN y hy.1), or_comm])
    ⟨hyN, by simp [within_empty]⟩⟩

/-- In the coordinates of an arc the vector from its middle points out of the body, outside the
coupons. -/
theorem pointsOut_arc (r : Fin Γ.arcs)
    (D : ThickChart {e | ∀ c top, (r, e) ∉ Γ.legs c top} (Γ.arc r)) {y₀ : ℝ × ℝ × ℝ}
    (hy₀ : y₀ ∈ box) (hc : ∀ c, Γ.arc r y₀ ∉ Γ.coupon c '' box) :
    PointsOut D.inv Γ.body (Γ.arc r y₀) (y₀ - (1 / 2, y₀.2.1, 0)) := by
  obtain ⟨N, hN, hND, hy₀N, hbody⟩ := Γ.exists_body_eq_arc r rfl D hy₀ hc
  have hsub := inter_subset_inter_left (within {e | ∀ c top, (r, e) ∉ Γ.legs c top}) hND
  refine pointsOut_of_convex
    (ι := Unit) (P := fun _ => Icc 0 1 ×ˢ univ ×ˢ Icc (-1) 1) (c := (1 / 2, y₀.2.1, 0))
    (D.isOpen_image_of_subset hN hND) (D.continuousOn_inv.mono (image_mono hsub))
    (fun y hy => D.inv_apply y (hsub hy))
    (fun _ => (convex_Icc _ _).prod (convex_univ.prod (convex_Icc _ _))) (fun _ => ?_)
    (fun y hy => by simpa using hbody y hy) ⟨hy₀N, box_subset_within _ hy₀⟩
  rw [interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc, interior_univ]
  norm_num

/-- The direction from the middle of an arc points out of the body also in the charts of every
manifold into which the graph is mapped smoothly.  It is the velocity of a line across the arc. -/
theorem exists_pointsOut_arc (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hi : ∀ w, Function.Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w)) (r : Fin Γ.arcs)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ box) (hc : ∀ c, Γ.arc r y ∉ Γ.coupon c '' box) : ∃ u,
      PointsOut (extChartAt (𝓡∂ (2 + 1)) (j (Γ.arc r y)) ∘ j) Γ.body (Γ.arc r y) u ∧
        HasDerivAt (fun t : ℝ => extChartAt (𝓡∂ (2 + 1)) (j (Γ.arc r y))
          (j (Γ.arc r (y + t • (y - (1 / 2, y.2.1, 0)))))) u 0 := by
  obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc r)
  exact ⟨_, pointsOut_comp_of_isThick (Γ.isThick_arc r) D hj hi hy (Γ.pointsOut_arc r D hy hc),
    hasDerivAt_comp_of_isThick (Γ.isThick_arc r) hj hi hy (by simp)⟩

/-- Vectors that point out of the body in the charts of a manifold into which the graph is mapped
smoothly. -/
theorem exists_pointsOut_comp (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hi : ∀ w, Function.Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w)) (w : W.W) :
    ∃ u, PointsOut (extChartAt (𝓡∂ (2 + 1)) (j w) ∘ j) Γ.body w u := by
  by_cases hw : w ∈ Γ.body
  · by_cases hc : ∃ c, w ∈ Γ.coupon c '' box
    · obtain ⟨c, y, hy, rfl⟩ := hc
      obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
      obtain ⟨v, hv⟩ := Γ.exists_pointsOut_coupon c C hy
      exact ⟨_, pointsOut_comp_of_isThick (Γ.isThick_coupon c) C hj hi hy hv⟩
    · obtain ⟨r, y, hy, rfl⟩ := (Γ.mem_body_iff.1 hw).resolve_left hc
      exact (Γ.exists_pointsOut_arc hj hi r hy (not_exists.1 hc)).imp fun u h => h.1
  · exact ⟨0, pointsOut_of_notMem Γ.isCompact_body.isClosed hw 0⟩

/-- **A vector that points out of the body** exists at every point of its frontier, and it is
tangent to the boundary of the manifold at its points. -/
theorem exists_pointsOut_body {w : W.W} (hw : w ∈ frontier Γ.body) :
    ∃ u : EuclideanSpace ℝ (Fin (2 + 1)), ((𝓡∂ (2 + 1)).IsBoundaryPoint w → u 0 = 0) ∧
      PointsOut (extChartAt (𝓡∂ (2 + 1)) w) Γ.body w u := by
  have hw := Γ.isCompact_body.isClosed.frontier_subset hw
  by_cases hc : ∃ c, w ∈ Γ.coupon c '' box
  · obtain ⟨c, y₀, hy₀, rfl⟩ := hc
    obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
    obtain ⟨v, hv⟩ := Γ.exists_pointsOut_coupon c C hy₀
    refine exists_pointsOut_of_isThick (Γ.isThick_coupon c) C hy₀ hv fun h => ?_
    have := (C.mem_boundary y₀ ⟨C.box_subset hy₀, by simp [within_empty]⟩).1 h
    simp at this
  · obtain ⟨r, y₀, hy₀, rfl⟩ := (Γ.mem_body_iff.1 hw).resolve_left hc
    obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc r)
    exact exists_pointsOut_of_isThick (Γ.isThick_arc r) D hy₀
      (Γ.pointsOut_arc r D hy₀ (not_exists.1 hc)) fun h => by simp

/-- **A flow out of the body**, which preserves the boundary of the manifold. -/
theorem exists_flow : ∃ F : Flow ℝ W.W,
    (∀ t w, F t w ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ w ∈ (𝓡∂ (2 + 1)).boundary W.W) ∧
      ∀ t < 0, ∀ w ∈ Γ.body, F t w ∈ interior Γ.body :=
  exists_flow_of_pointsOut Γ.isCompact_body.isClosed fun _ => Γ.exists_pointsOut_body

end RibbonGraph

end FurtherTheory.GraphHQFT

end
