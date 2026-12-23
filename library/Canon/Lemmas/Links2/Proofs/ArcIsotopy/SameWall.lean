/-
Ambient isotopic simple arcs with both ends at one marked boundary point have the same class.
-/
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.Distinct
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.Winding

/-!
# Simple arcs with both ends at one marked boundary point

Two simple arcs with both ends at one marked boundary point whose points are ambient isotopic have
the same class in the skein algebra: they may be taken to start and end along two fixed rays, in the
same order.

## Main results

* `Published2.Links.ArcIsotopy.IsEndChart.exists_straight_wall`: straight ends.
* `Published2.Links.ArcIsotopy.mk_eq_of_wall`: the classes agree.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.ArcIsotopy

open Canon Canon.MarkedSurface
open _root_.MarkedSurface (AmbientIsotopic exists_isotopy_symm exists_isotopy_trans)
open Published2.Links.MarkedSurface (isParamChange_turn turnSign)
open Skein.RelFibred (halfPoint)

variable {S : Canon.MarkedSurface} {U : Set S.carrier} {A B : SimpleArc S}

/-- The direction in which a simple arc run backwards starts. -/
theorem SimpleArc.curveVelocityWithin_reverse (A : SimpleArc S) :
    curveVelocityWithin S true A.reverse.curve 0 = endVelocity S A.curve true := by
  have h := (isParamChange_turn true true).endVelocity_comp rfl A.contMDiffOn false
  have hd : derivWithin (fun t : ℝ => 1 - t) (Icc 0 1) 0 = -1 :=
    ((hasDerivAt_id (0 : ℝ)).const_sub 1).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))
  have e : turnSign true * derivWithin (fun t : ℝ => 1 - t) (paramDomain true)
      (endParam false) = 1 := by
    show -1 * derivWithin (fun t : ℝ => 1 - t) (Icc 0 1) 0 = 1
    rw [hd]
    norm_num
  refine Eq.trans ?_ (h.trans ?_)
  · exact (one_smul ℝ _).symm
  · refine (congrArg (· • _) e).trans (one_smul ℝ _)

/-- The slope of a plane curve as a function of its first coordinate. -/
private theorem deriv_slope {b : ℝ → EuclideanSpace ℝ (Fin 2)} (hb : ContDiff ℝ ∞ b) {l : ℝ → ℝ}
    (hl : ContDiff ℝ ∞ l) (hl0 : l 0 = 0) (hld : 0 < deriv l 0) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t ∈ Icc 0 ε, b (l t) 0 = t) :
    0 < deriv b 0 0 ∧ deriv b 0 1 = deriv b 0 0 * deriv (fun t => b (l t) 1) 0 := by
  have hd : ∀ i, HasDerivAt (fun t => b (l t) i) (deriv b 0 i * deriv l 0) 0 := fun i => by
    have h1 := deriv_apply hb 0 i
    exact (h1.2 ▸ (h1.1.differentiable (by simp) 0).hasDerivAt).comp_of_eq 0
      (hl.differentiable (by simp) 0).hasDerivAt hl0.symm
  have h0 : (0 : ℝ) ∈ Icc 0 ε := left_mem_Icc.2 hε.le
  have h1 : deriv b 0 0 * deriv l 0 = 1 :=
    (uniqueDiffOn_Icc hε 0 h0).eq_deriv _ (hd 0).hasDerivWithinAt
      ((hasDerivWithinAt_id 0 _).congr h (h 0 h0))
  refine ⟨pos_of_mul_pos_left (h1 ▸ one_pos) hld.le, ?_⟩
  rw [(hd 1).deriv, mul_left_comm, h1, mul_one]

/-- **Straight ends**: a simple arc with both ends at a marked boundary point is isotopic to one
that starts and ends along two fixed rays. -/
theorem IsEndChart.exists_straight_wall {q : EuclideanHalfSpace 2 → S.carrier}
    (hq : IsEndChart S (𝓡∂ 2) q (halfPoint 0 0) U) (h0 : A.curve 0 = q (halfPoint 0 0))
    (h1 : A.curve 1 = q (halfPoint 0 0)) :
    ∃ (B : SimpleArc S) (ε : ℝ), A.diagram.IsIsotopic B.diagram ∧ (ε = 1 ∨ ε = -1) ∧
      B.curve 0 = A.curve 0 ∧ B.curve 1 = A.curve 1 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, B.curve t = q (halfPoint t (ε * t)) ∧
        B.curve (1 - t) = q (halfPoint t (-(ε * t))) := by
  obtain ⟨δ, hδ, b, hb, hb0, hbA, hbd, hbv⟩ := hq.exists_wall_coordinates h0
  obtain ⟨δ', hδ', c, hc, hc0, hcA, hcd, hcv⟩ := hq.exists_wall_coordinates (A := A.reverse)
    (by simpa using h1)
  have hb1 := deriv_apply hb 0 0
  have hc1 := deriv_apply hc 0 0
  obtain ⟨θ, η, hη, hθ, hθd, hθ0, hθ1, hinv⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_rightInverse_ends (lt_min hδ.1 hδ'.1) hb1.1
      hc1.1 (by simp [hb0]) (by simp [hc0])
      (fun t ht => (hbA t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).1)
      (fun t ht => (hcA t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).1) (hb1.2 ▸ hbd) (hc1.2 ▸ hcd)
  have hw := isParamChange_of_deriv_pos hθ hθd hθ0 hθ1
  let l : ℝ → ℝ := fun t => 1 - θ (1 - t)
  have hl : ContDiff ℝ ∞ l := contDiff_const.sub (hθ.comp (contDiff_const.sub contDiff_id))
  have hl0 : l 0 = 0 := by simp [l, hθ1]
  have hld : 0 < deriv l 0 := by
    simp only [l, deriv_const_sub, deriv_comp_const_sub, neg_neg]
    exact hθd _
  let β : ℝ → ℝ := fun t => b (θ t) 1
  let γ : ℝ → ℝ := fun t => c (l t) 1
  have hβ : ContDiff ℝ ∞ β := (deriv_apply hb 0 1).1.comp hθ
  have hγ : ContDiff ℝ ∞ γ := (deriv_apply hc 0 1).1.comp hl
  obtain ⟨hb2, hb3⟩ := deriv_slope hb hθ hθ0 (hθd 0) hη fun t ht => (hinv t ht).2.1
  obtain ⟨hc2, hc3⟩ := deriv_slope hc hl hl0 hld hη fun t ht => (hinv t ht).2.2.2
  have hne : deriv β 0 ≠ deriv γ 0 := fun e => by
    have e1 : deriv b 0 = (deriv b 0 0 * (deriv c 0 0)⁻¹) • deriv c 0 := PiLp.ext fun i => by
      rw [PiLp.smul_apply, smul_eq_mul, mul_assoc]
      fin_cases i
      · show deriv b 0 0 = deriv b 0 0 * ((deriv c 0 0)⁻¹ * deriv c 0 0)
        rw [inv_mul_cancel₀ hc2.ne', mul_one]
      · show deriv b 0 1 = deriv b 0 0 * ((deriv c 0 0)⁻¹ * deriv c 0 1)
        rw [hc3, inv_mul_cancel_left₀ hc2.ne', hb3]
        exact congrArg _ e
    have h2 := A.isTransverse.2.2.2.2.2.2.2 0 0 rfl rfl false true (h0.trans h1.symm) (by simp)
      (deriv b 0 0 * (deriv c 0 0)⁻¹) (by positivity)
    refine h2 ?_
    rw [SimpleArc.curveVelocityWithin_reverse] at hcv
    rw [← hcv, endVelocity]
    refine (one_smul ℝ _).trans (hbv.symm.trans ?_)
    exact (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) q (halfPoint 0 0)) e1).trans
      (map_smul (mfderiv (𝓡∂ 2) (𝓡∂ 2) q (halfPoint 0 0)) _ (deriv c 0))
  -- the two ends after a motion
  obtain ⟨Ξ, ε, hΞ, hε, hray⟩ : ∃ (Ξ : ℝ → S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier) (ε : ℝ),
      IsMotion Ξ ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, Ξ 1 (q (halfPoint t (β t))) = q (halfPoint t (ε * t)) ∧
        Ξ 1 (q (halfPoint t (γ t))) = q (halfPoint t (-(ε * t))) := by
    have hβ0 : β 0 = 0 := by simp [β, hθ0, hb0]
    have hγ0 : γ 0 = 0 := by simp [γ, hl0, hc0]
    rcases hne.lt_or_gt with h | h
    · obtain ⟨Ξ, hΞ, -, hray⟩ := hq.exists_start_rays hγ hβ hγ0 hβ0 h
      exact ⟨Ξ, -1, hΞ, .inr rfl, hray.mono fun t ht => by simpa using ht.symm⟩
    · obtain ⟨Ξ, hΞ, -, hray⟩ := hq.exists_start_rays hβ hγ hβ0 hγ0 h
      exact ⟨Ξ, 1, hΞ, .inl rfl, hray.mono fun t ht => by simpa using ht⟩
  have hiso : A.diagram.IsIsotopic ((A.comp hw).move hΞ).diagram :=
    (CurveDiagram.IsIsotopic.of_image_eq (SimpleArc.image_diagram_comp hw).symm).trans _ _ _
      (SimpleArc.isIsotopic_move hΞ)
  refine ⟨(A.comp hw).move hΞ, ε, hiso, hε, ?_, ?_, ?_⟩
  · show Ξ 1 (A.curve (θ 0)) = _
    rw [hθ0, hΞ.fix 1 _ A.curve_zero_mem]
  · show Ξ 1 (A.curve (θ 1)) = _
    rw [hθ1, hΞ.fix 1 _ A.curve_one_mem]
  · filter_upwards [hray, Ioc_mem_nhdsGT hη] with t ht htη
    obtain ⟨h2, h3, h4, h5⟩ := hinv t ⟨htη.1.le, htη.2⟩
    have h6 := (hbA _ ⟨h2.1, h2.2.trans (min_le_left _ _)⟩).2
    have h7 := (hcA _ ⟨h4.1, h4.2.trans (min_le_right _ _)⟩).2
    rw [h3] at h6
    rw [h5, SimpleArc.reverse_curve, sub_sub_cancel] at h7
    exact ⟨(congrArg (Ξ 1) h6.symm).trans ht.1, (congrArg (Ξ 1) h7.symm).trans ht.2⟩

/-- **Ambient isotopic simple arcs with both ends at one marked boundary point have the same
class.** -/
theorem mk_eq_of_wall (hb : (𝓡∂ 2).IsBoundaryPoint (A.curve 0)) (h01 : A.curve 1 = A.curve 0)
    (h : AmbientIsotopic (S.marked : Set S.carrier) (A.curve '' Icc 0 1) (B.curve '' Icc 0 1)) :
    ClassicalSkeinAlgebra.mk A.diagram = ClassicalSkeinAlgebra.mk B.diagram := by
  obtain ⟨q, hq, hq0⟩ := exists_isEndChart_halfPlane A.curve_zero_mem hb isOpen_univ (mem_univ _)
  have hB := ends_of_ambientIsotopic h01 h
  obtain ⟨A', ε, hA, hε, hA0, hA1, hAr⟩ := hq.exists_straight_wall hq0.symm (h01.trans hq0.symm)
  obtain ⟨B', ε', hB', hε', hB0, hB1, hBr⟩ := hq.exists_straight_wall (hB.1.trans hq0.symm)
    (hB.2.trans hq0.symm)
  have hAB := exists_isotopy_trans (exists_isotopy_symm (SimpleArc.ambientIsotopic hA))
    (exists_isotopy_trans h (SimpleArc.ambientIsotopic hB'))
  -- the second arc, run in the direction of the isotopy
  obtain ⟨C, ε'', hC, hε'', hCr, ⟨K⟩⟩ : ∃ (C : SimpleArc S) (ε'' : ℝ),
      B'.diagram.IsIsotopic C.diagram ∧ (ε'' = 1 ∨ ε'' = -1) ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, C.curve t = q (halfPoint t (ε'' * t)) ∧
        C.curve (1 - t) = q (halfPoint t (-(ε'' * t)))) ∧ Nonempty (ArcHomotopy A' C) := by
    rcases exists_arcHomotopy hAB with hK | hK
    · exact ⟨B', ε', .refl _, hε', hBr, hK⟩
    · refine ⟨B'.reverse, -ε', B'.isIsotopic_reverse, by rcases hε' with rfl | rfl <;> simp,
        hBr.mono fun t ht => ?_, hK⟩
      simpa using ht.symm
  have hK0 := K.ends
  have hrange : range q ∈ 𝓝 (A'.curve 0) := by
    rw [hA0, ← hq0]
    exact hq.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self _)
  have hrange' : range q ∈ 𝓝 (A'.reverse.curve 0) := by simpa [hA1, h01, hA0] using hrange
  have hstart : A'.curve 0 = q (halfPoint 0 0) := hA0.trans hq0.symm
  have hend : A'.curve 1 = q (halfPoint 0 0) := (hA1.trans h01).trans hq0.symm
  have hIcc : ∀ {C : SimpleArc S} {η : ℝ}, C.curve 0 = q (halfPoint 0 0) →
      C.curve 1 = q (halfPoint 0 0) → (∀ᶠ t : ℝ in 𝓝[>] 0, C.curve t = q (halfPoint t (η * t)) ∧
        C.curve (1 - t) = q (halfPoint t (-(η * t)))) →
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 d, C.curve t = q (halfPoint t (η * t)) ∧
        C.curve (1 - t) = q (halfPoint t (-(η * t))) := fun h0 h1 h =>
    eventually_forall_Icc (by simp [h0, h1]) h
  have hhalf : ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hA' := hIcc hstart hend hAr
  have hC' := hIcc (hK0.1.trans hstart) (hK0.2.trans hend) hCr
  have hKr : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d ∪ Icc (1 - d) 1,
      K.toFun u t ∈ range q := by
    filter_upwards [K.eventually_mem hrange, K.reverse.eventually_mem hrange'] with
      d h1 h2 u hu t ht
    rcases ht with ht | ht
    · exact h1 u hu t ht
    · have := h2 u hu (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact (congrArg (K.toFun u) (sub_sub_cancel 1 t)) ▸ this
  obtain rfl : ε = ε'' := by
    obtain ⟨d, ⟨hd0, hd1⟩, h1, h2, h3⟩ := (hhalf.and (hA'.and (hC'.and hKr))).exists
    exact K.eq_of_wall hq hε hε'' hd0 hd1 h3 h1 h2
  obtain ⟨d, ⟨hd0, hd1⟩, h1, h2, h3, h4⟩ := (hhalf.and (hA'.and (hC'.and
    ((K.eventually_isNullSegment hq hstart (by
      filter_upwards [hAr, hCr] with t h1 h2 using h2.1.trans h1.1.symm)).and
        (K.reverse.eventually_isNullSegment hq (by simpa using hend) (by
          filter_upwards [hAr, hCr] with t h1 h2 using h2.2.trans h1.2.symm)))))).exists
  rw [SimpleArc.mk_eq_of_isIsotopic hA, SimpleArc.mk_eq_of_isIsotopic (hB'.trans _ _ _ hC)]
  refine K.mk_eq hd0 hd1 ?_ h3 h4
  rintro t (ht | ht)
  · exact (h2 t ht).1.trans (h1 t ht).1.symm
  · have ht' : 1 - t ∈ Icc 0 d := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using (h2 _ ht').2.trans (h1 _ ht').2.symm

end Published2.Links.ArcIsotopy

end
