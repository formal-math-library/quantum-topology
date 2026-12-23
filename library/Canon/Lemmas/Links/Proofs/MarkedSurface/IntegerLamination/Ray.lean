import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PunctureStraight

/-!
# Rays at a marked point in the interior

Every marked point in the interior of a surface has a chart which contains no other marked point.
In it an arc of a diagram with straight pieces at the point starts along a ray; if an arc starts
along rays, then its pieces in all small balls are straight.

## Main results

* `exists_punctureChart`: the chart.
* `exists_ray`, `eventually_isStraight`: straight pieces and rays.
-/

noncomputable section

open Set Topology Canon.MarkedSurface Canon.MarkedSurface.CurveDiagram
open scoped Manifold ContDiff

namespace Published.Links.IntegerLamination

variable {M : Canon.MarkedSurface} {D : CurveDiagram M} {i : Fin D.numCurves} {Q : PunctureChart M}

/-- Every marked point in the interior has a chart that contains no other marked point. -/
theorem exists_punctureChart {p : M.carrier} (hp : p ∈ M.marked) (hb : p ∉ M.boundary) :
    ∃ Q : PunctureChart M, Q.toFun 0 = p := by
  obtain ⟨Φ, hΦ, -⟩ := Canon.isLocalDiffeomorphAt_extChartAt
    (((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p).resolve_right hb)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target
      (M.marked.finite_toSet.sdiff (t := {p})).isClosed.isOpen_compl) (Φ p)
    ⟨Φ.map_source hΦ, fun h ↦ h.2 (Φ.left_inv hΦ)⟩
  set b := OpenPartialHomeomorph.univBall (Φ p) r
  have hbr z : b z ∈ Metric.ball (Φ p) r := by
    rw [← OpenPartialHomeomorph.univBall_target (Φ p) hr]
    exact b.map_source (by simp [b])
  have hb0 : Φ.symm (b 0) = p := by
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact Φ.left_inv hΦ
  have hf : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (Φ.symm ∘ b) := fun z ↦
    ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (hball (hbr z)).1)).comp z
      OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffAt)
  have hg z : MDifferentiableAt (𝓡∂ 2) (𝓡 2) (b.symm ∘ Φ) (Φ.symm (b z)) := by
    have hz := (hball (hbr z)).1
    refine ContMDiffAt.mdifferentiableAt (n := ∞) (ContMDiffAt.comp _ ?_
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (Φ.map_target hz)))) (by simp)
    rw [show Φ (Φ.symm (b z)) = b z from Φ.right_inv hz]
    exact (OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
      (Metric.isOpen_ball.mem_nhds (hbr z))).contMDiffAt
  have hgf : (b.symm ∘ Φ) ∘ (Φ.symm ∘ b) = id := funext fun z ↦
    (congrArg b.symm (Φ.right_inv (hball (hbr z)).1)).trans (b.left_inv (by simp [b]))
  refine ⟨⟨Φ.symm ∘ b, hf, Function.LeftInverse.injective (congrFun hgf), fun z ↦ ?_,
    show Φ.symm (b 0) ∈ M.marked from hb0 ▸ hp, subset_antisymm ?_ ?_⟩, hb0⟩
  · have := mfderiv_comp z (hg z) ((hf z).mdifferentiableAt (by simp))
    rw [hgf, mfderiv_id] at this
    exact Function.LeftInverse.injective fun v ↦ (DFunLike.congr_fun this v).symm
  · rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact (by_contra fun h ↦ (hball (hbr z)).2 ⟨hz, h⟩ : Φ.symm (b z) = p).trans hb0.symm
  · rintro _ rfl
    exact ⟨mem_range_self 0, show Φ.symm (b 0) ∈ M.marked from hb0 ▸ hp⟩

/-- An arc of a diagram with straight pieces at a marked point starts there along a ray. -/
theorem exists_ray {R : ℝ} {ℓ σ θ : D.EndsAt (Q.toFun 0) → ℝ} (h : D.IsStraight Q R ℓ σ θ)
    (hi : D.isArc i = true) {b : Bool} (hb : D.curve i (endParam b) = Q.toFun 0) :
    ∃ e, ∀ᶠ u in 𝓝[≥] (0 : ℝ), D.curve i (orient (!b) u) = Q.polar (σ e * u) (θ e) := by
  let e : D.EndsAt (Q.toFun 0) := ⟨⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, hb⟩
  refine ⟨e, ?_⟩
  filter_upwards [Icc_mem_nhdsGE (h.pos e)] with u hu
  rw [PunctureChart.polar, ← h.endPath_eq e u hu]
  exact (Q.coords.left_inv' (h.mem_range e u hu)).symm

/-- If a diagram of one curve starts along rays at a marked point, then its pieces in all small
balls about the point are straight. -/
theorem eventually_isStraight (h1 : ∀ j, j = i) {σ θ : Bool → ℝ} (hσ : ∀ b, 0 < σ b)
    (hray : ∀ b, D.curve i (endParam b) = Q.toFun 0 →
      ∀ᶠ u in 𝓝[≥] (0 : ℝ), D.curve i (orient (!b) u) = Q.polar (σ b * u) (θ b)) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), D.IsStraight Q R (fun e ↦ R / σ e.1.1.2) (fun e ↦ σ e.1.1.2)
      fun e ↦ θ e.1.1.2 := by
  obtain ⟨ℓ, R₀, hR₀, hℓ, P⟩ := exists_hasEndPieces D Q (P := fun e l ↦ ∀ u ∈ Icc 0 l,
      D.endCurve e.1 u = Q.polar (σ e.1.1.2 * u) (θ e.1.1.2)) fun ⟨⟨⟨j, b⟩, hj⟩, he⟩ ↦ by
    obtain rfl := h1 j
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (hray b he)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with l hl u hu
    exact hsub ⟨hu.1, hu.2.trans_lt hl⟩
  have hsmall : ∀ᶠ R in 𝓝[>] (0 : ℝ), R ≤ R₀ ∧ ∀ e : D.EndsAt (Q.toFun 0), R / σ e.1.1.2 ≤ ℓ e :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds <| (eventually_le_nhds hR₀).and <|
      Filter.eventually_all.2 fun e ↦ (eventually_le_nhds (mul_pos (P.pos e) (hσ e.1.1.2))).mono
        fun R hR ↦ (div_le_iff₀ (hσ _)).2 hR
  filter_upwards [hsmall, self_mem_nhdsWithin] with R ⟨hRR₀, hRℓ⟩ hR
  refine ⟨⟨fun e ↦ div_pos hR (hσ _), fun e ↦ (hRℓ e).trans_lt (P.lt_half e),
    fun e u hu ↦ P.mem_range e u ⟨hu.1, hu.2.trans (hRℓ e)⟩, fun j t ht hjt ↦ ?_⟩,
    fun e ↦ hσ _, fun e ↦ mul_div_cancel₀ R (hσ _).ne', fun e u hu ↦ ?_⟩
  · obtain ⟨e, he, u, hu, rfl⟩ := P.exists_piece j t ht
      (image_mono (Metric.ball_subset_ball hRR₀) hjt)
    refine ⟨e, he, u, ⟨hu.1, (lt_div_iff₀' (hσ _)).2 ?_⟩, rfl⟩
    obtain ⟨y, hy, hyu⟩ := hjt
    obtain rfl : y = polarPlane (σ e.1.1.2 * u) (θ e.1.1.2) := Q.injective <| by
      rw [hyu, ← he]
      exact hℓ e u (Ico_subset_Icc_self hu)
    simpa [abs_of_nonneg (mul_nonneg (hσ _).le hu.1)] using hy
  · rw [endPath, hℓ e u ⟨hu.1, hu.2.trans (hRℓ e)⟩, PunctureChart.polar, PunctureChart.coords_toFun]

end Published.Links.IntegerLamination

end
