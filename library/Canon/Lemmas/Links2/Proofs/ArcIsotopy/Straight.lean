/-
Simple arcs that are straight near their start.
-/
import Canon.Lemmas.Analysis.EndInverse
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.InnerGerm
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.WallGerm
import Canon.Other.Proofs.Lemmas.Skein.TangleMap

/-!
# Straight starts

Every simple arc is isotopic to one that starts along a fixed ray of an end chart at its start.  The
isotopy does not move the points near the other end when this end lies outside the chart.

## Main definitions and results

* `Published2.Links.ArcIsotopy.IsStartChange`: changes of a simple arc near its start.
* `Published2.Links.ArcIsotopy.IsEndChart.exists_isStartChange_inner`,
  `Published2.Links.ArcIsotopy.IsEndChart.exists_isStartChange_wall`: the straight arcs.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.ArcIsotopy

open Canon Canon.MarkedSurface
open Published2.Links.MarkedSurface (IsParamChange turnSign)
open Skein.RelFibred (halfPoint)

variable {S : Canon.MarkedSurface} {U : Set S.carrier} {A B C : SimpleArc S}

variable (U A B) in
/-- The simple arc `B` is isotopic to `A`, has the same ends and agrees with `A` near the second end
when that end lies outside `U`. -/
structure IsStartChange : Prop where
  isIsotopic : A.diagram.IsIsotopic B.diagram
  zero : B.curve 0 = A.curve 0
  one : B.curve 1 = A.curve 1
  near_one : (∀ᶠ t in 𝓝[<] (1 : ℝ), A.curve t ∉ U) → ∀ᶠ t in 𝓝[<] (1 : ℝ), B.curve t = A.curve t

/-- Changes near the start may follow each other. -/
theorem IsStartChange.trans (h : IsStartChange U A B) (h' : IsStartChange U B C) :
    IsStartChange U A C where
  isIsotopic := h.isIsotopic.trans _ _ _ h'.isIsotopic
  zero := h'.zero.trans h.zero
  one := h'.one.trans h.one
  near_one hA := by
    have h1 := h.near_one hA
    filter_upwards [h1, h'.near_one (by filter_upwards [h1, hA] with t ht ht' using ht ▸ ht')] with
      t ht ht' using ht'.trans ht

/-- Motions inside the set are changes near the start. -/
theorem isStartChange_move {Ξ : ℝ → S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier} (hΞ : IsMotion Ξ)
    (hU : ∀ s, ∀ x ∉ U, Ξ s x = x) : IsStartChange U A (A.move hΞ) where
  isIsotopic := SimpleArc.isIsotopic_move hΞ
  zero := hΞ.fix 1 _ A.curve_zero_mem
  one := hΞ.fix 1 _ A.curve_one_mem
  near_one hA := hA.mono fun _ ht => hU 1 _ ht

/-- Smooth increasing functions that fix the ends of the unit interval are changes of parameter. -/
theorem isParamChange_of_deriv_pos {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hd : ∀ t, 0 < deriv w t)
    (h0 : w 0 = 0) (h1 : w 1 = 1) : IsParamChange true false w where
  contDiffOn := hw.contDiffOn
  deriv_pos t ht := by
    show 0 < turnSign false * derivWithin w (Icc 0 1) t
    rw [(hw.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    simpa [turnSign] using hd t
  apply_endParam _ b := by cases b; exacts [h0, h1]
  apply_add_one h := absurd h (by simp)

/-- **Straight starts at inner marked points.** -/
theorem IsEndChart.exists_isStartChange_inner {q : ℂ → S.carrier}
    (hq : IsEndChart S 𝓘(ℝ, ℂ) q 0 U) (h0 : A.curve 0 = q 0) :
    ∃ B : SimpleArc S, IsStartChange U A B ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, B.curve t = q t := by
  obtain ⟨Ξ, hΞ, hU, h⟩ := hq.exists_start_ray h0
  exact ⟨A.move hΞ, isStartChange_move hΞ hU, h⟩

/-- The start of a simple arc at a marked boundary point in the coordinates of the half-plane. -/
theorem IsEndChart.exists_wall_coordinates {q : EuclideanHalfSpace 2 → S.carrier}
    (hq : IsEndChart S (𝓡∂ 2) q (halfPoint 0 0) U) (h0 : A.curve 0 = q (halfPoint 0 0)) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ b : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ b ∧ b 0 = 0 ∧
      (∀ t ∈ Icc 0 δ, 0 ≤ b t 0 ∧ q (halfPoint (b t 0) (b t 1)) = A.curve t) ∧ deriv b 0 0 ≠ 0 ∧
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) q (halfPoint 0 0) (deriv b 0) : EuclideanSpace ℝ (Fin 2)) =
        curveVelocityWithin S true A.curve 0 := by
  obtain ⟨δ, hδ, b, hb, hbA, hv⟩ := hq.exists_coordinates h0
  have h00 : (𝓡∂ 2).IsBoundaryPoint (halfPoint 0 0) :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (mem_chart_source _ (halfPoint 0 0))).2 (max_self 0)
  have hb0 : b 0 = 0 := by
    obtain ⟨z, hz, hzA⟩ := hbA 0 (left_mem_Icc.2 hδ.1.le)
    rw [← hz, hq.injective (hzA.trans h0)]
    exact PiLp.ext fun i => by fin_cases i; exacts [max_self 0, rfl]
  refine ⟨δ, hδ, b, hb, hb0, fun t ht => ?_, fun h => ?_, hv⟩
  · obtain ⟨z, hz, hzA⟩ := hbA t ht
    have e : z.1 = b t := hz
    rw [← hzA, ← e]
    exact ⟨z.2, congrArg q (Skein.RelFibred.halfPoint_eta z)⟩
  · have hbp : (𝓡∂ 2).IsBoundaryPoint (q (halfPoint 0 0)) :=
      ((hq.isLocalDiffeomorph _).isBoundaryPoint_iff (by simp)).1 h00
    have h1 := (A.isTransverse.2.2.2.1 0 rfl false).2 (by
      show (𝓡∂ 2).IsBoundaryPoint (A.curve 0)
      rwa [h0])
    refine h1 ?_
    have h2 := Canon.Skein.mfderiv_apply_zero_of_isBoundaryPoint
      ((hq.isLocalDiffeomorph _).mdifferentiableAt (by simp)) h00 hbp _ h
    rw [endVelocity]
    show (1 : ℝ) * curveVelocityWithin S true A.curve 0 0 = 0
    rw [one_mul, ← hv]
    exact h2

/-- The coordinates of a smooth curve in the plane have the coordinates of the velocity as
derivatives. -/
theorem deriv_apply {b : ℝ → EuclideanSpace ℝ (Fin 2)} (hb : ContDiff ℝ ∞ b) (t : ℝ) (i : Fin 2) :
    ContDiff ℝ ∞ (fun t => b t i) ∧ deriv (fun t => b t i) t = deriv b t i :=
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  ⟨L.contDiff.comp hb,
    (L.hasFDerivAt.comp_hasDerivAt t (hb.differentiable (by simp) t).hasDerivAt).deriv⟩

/-- **Straight starts at marked boundary points.** -/
theorem IsEndChart.exists_isStartChange_wall {q : EuclideanHalfSpace 2 → S.carrier}
    (hq : IsEndChart S (𝓡∂ 2) q (halfPoint 0 0) U) (h0 : A.curve 0 = q (halfPoint 0 0)) :
    ∃ B : SimpleArc S, IsStartChange U A B ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, B.curve t = q (halfPoint t t) := by
  obtain ⟨δ, hδ, b, hb, hb0, hbA, hd, -⟩ := hq.exists_wall_coordinates h0
  have h1 := deriv_apply hb 0 0
  obtain ⟨θ, ε, hε, hθ, hθd, hθ0, hθ1, hinv⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_rightInverse_ends hδ.1 h1.1 contDiff_id
      (by simp [hb0]) rfl (fun t ht => (hbA t ht).1) (fun t ht => ht.1) (h1.2 ▸ hd) (by simp)
  have hw := isParamChange_of_deriv_pos hθ hθd hθ0 hθ1
  -- the second coordinate as a function of the first one
  let β : ℝ → ℝ := fun t => b (θ t) 1
  have hβ : ContDiff ℝ ∞ β := (deriv_apply hb 0 1).1.comp hθ
  obtain ⟨Ξ, hΞ, hU, hray⟩ := hq.exists_start_rays hβ
    (c := fun t => (deriv β 0 - 1) * t) (contDiff_const.mul contDiff_id) (by simp [β, hθ0, hb0])
    (mul_zero _) (by
      rw [deriv_const_mul _ differentiableAt_id, deriv_id'']
      linarith)
  have hcomp : IsStartChange U A (A.comp hw) :=
    ⟨.of_image_eq (SimpleArc.image_diagram_comp hw).symm, congrArg A.curve hθ0,
      congrArg A.curve hθ1, fun _ => by
        filter_upwards [Ioo_mem_nhdsLT (show 1 - ε < 1 by linarith)] with t ht
        have h2 := (hinv (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.2.2
        rw [sub_sub_cancel, id_eq] at h2
        exact congrArg A.curve (by linarith)⟩
  refine ⟨(A.comp hw).move hΞ, hcomp.trans (isStartChange_move hΞ hU), ?_⟩
  filter_upwards [hray, Ioc_mem_nhdsGT hε] with t ht htε
  obtain ⟨h2, h3, -⟩ := hinv t ⟨htε.1.le, htε.2⟩
  rw [← ht.1]
  show Ξ 1 (A.curve (θ t)) = _
  rw [← (hbA _ h2).2, h3]

end Published2.Links.ArcIsotopy

end
