/-
The start of a simple arc in the coordinates of an end chart.
-/
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.EndChart
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension

/-!
# The start of a simple arc in coordinates

Near its start a simple arc is, in the coordinates of an end chart, a piece of a smooth curve of the
vector space that is defined for all times.  The differential of the chart takes the velocity of
this curve to the velocity of the arc.

## Main results

* `Published2.Links.ArcIsotopy.IsEndChart.exists_coordinates`: the coordinates.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.ArcIsotopy

open Canon Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {q : H → S.carrier} {o : H}
  {U : Set S.carrier} {A : SimpleArc S}

/-- **The start of a simple arc in the coordinates of an end chart.** -/
theorem IsEndChart.exists_coordinates (hq : IsEndChart S J q o U) (h0 : A.curve 0 = q o) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ b : ℝ → E, ContDiff ℝ ∞ b ∧
      (∀ t ∈ Icc 0 δ, ∃ z, J z = b t ∧ q z = A.curve t) ∧
      (mfderiv J (𝓡∂ 2) q o (deriv b 0) : EuclideanSpace ℝ (Fin 2)) =
        curveVelocityWithin S true A.curve 0 := by
  have : Nonempty H := ⟨o⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the arc starts inside the chart
  obtain ⟨δ, hδ, hδA⟩ : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc 0 δ, A.curve t ∈ range q := by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (A.continuousOn 0 h01
      (h0 ▸ hq.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self o)))
    obtain ⟨δ, hδ0, hδ⟩ := exists_between (lt_min hε one_pos)
    rw [lt_min_iff] at hδ
    exact ⟨δ, ⟨hδ0, hδ.2⟩, fun t ht => hsub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hδ.1, ht.1, ht.2.trans hδ.2.le⟩⟩
  have hδI : Icc 0 δ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hδ.2.le
  let c : ℝ → H := fun t => invFunOn q univ (A.curve t)
  have hleft : ∀ z, invFunOn q univ (q z) = z := fun z =>
    hq.injective.injOn.leftInvOn_invFunOn (mem_univ z)
  have hqc : ∀ t ∈ Icc 0 δ, q (c t) = A.curve t := fun t ht => by
    obtain ⟨z, hz⟩ := hδA t ht
    simp only [c, ← hz, hleft]
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ c (Icc 0 δ) := fun t ht => by
    obtain ⟨z, hz⟩ := hδA t ht
    have h : ContMDiffAt (𝓡∂ 2) J ∞ (invFunOn q univ) (A.curve t) := hz ▸
      (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hq.injective.injOn (mem_univ z)
        (hq.isLocalDiffeomorph z)).contMDiffAt
    exact h.comp_contMDiffWithinAt t ((A.contMDiffOn t (hδI ht)).mono hδI)
  have hc0 : c 0 = o := by simp only [c, h0, hleft]
  obtain ⟨b, hb, hbc⟩ := exists_contDiff_eqOn_Icc hδ.1
    ((J.contMDiff.comp_contMDiffOn hc).contDiffOn)
  refine ⟨δ, hδ, b, hb, fun t ht => ⟨c t, (hbc ht).symm, hqc t ht⟩, ?_⟩
  have h0δ : (0 : ℝ) ∈ Icc 0 δ := left_mem_Icc.2 hδ.1.le
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) J c (Icc 0 δ) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv b 0)) := by
    refine ⟨(hc 0 h0δ).continuousWithinAt, ?_⟩
    have h2 : HasFDerivWithinAt b (ContinuousLinearMap.toSpanSingleton ℝ (deriv b 0)) (Icc 0 δ) 0 :=
      ((hb.differentiable (by simp) 0).hasDerivAt.hasFDerivAt).hasFDerivWithinAt
    simp only [writtenInExtChartAt, mfld_simps]
    exact h2.congr (fun t ht => (hbc ht).symm) (hbc h0δ).symm
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (q ∘ c) (Icc 0 δ) 0
      ((mfderiv J (𝓡∂ 2) q (c 0)).comp (ContinuousLinearMap.toSpanSingleton ℝ (deriv b 0))) :=
    ((hq.isLocalDiffeomorph (c 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
      0 h1
  have h3 := (h2.congr_of_eventuallyEq (f₁ := A.curve)
    (eventually_of_mem self_mem_nhdsWithin fun t ht => (hqc t ht).symm)
    (hqc 0 h0δ).symm).mono_of_mem_nhdsWithin (t := Icc 0 1) (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ.1)] with t ht
        ht' using ⟨ht.1, ht'.le⟩)
  rw [curveVelocityWithin, show paramDomain true = Icc 0 1 from rfl,
    h3.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_Icc zero_lt_one 0 h01)), hc0]
  exact congrArg (fun v : E => (mfderiv J (𝓡∂ 2) q o v : EuclideanSpace ℝ (Fin 2)))
    (one_smul ℝ (deriv b 0)).symm

end Published2.Links.ArcIsotopy

end
