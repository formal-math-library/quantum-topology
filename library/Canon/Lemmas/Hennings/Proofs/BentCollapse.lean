/-
The collapse of a bent surface to the surface before the bend.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentSurface

/-!
# The collapse of a bend

The bend of a surface is collapsed onto the disc which it replaced, along the first coordinate of
the chart. This is a continuous map of the bent surface to the old one which fixes all points
outside the chart.

## Main results

* `AdditionalLemmas.Hennings.exists_collapse`: this map.
-/

open Set Metric FloerAnalysis.BendLevel FurtherProofs.KuperbergFramed
open Canon.BirthModel (Space flat height)
open scoped Manifold ContDiff

namespace AdditionalLemmas.Hennings

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h h' : M → ℝ} {ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

private theorem continuous_dilate_zero : Continuous fun p : Space => dilate 0 p := by
  have h : Continuous fun p : Space => ((0 : ℝ), p) := by fun_prop
  exact (contDiff_dilate.continuous.comp h).congr fun p => rfl

/-- **A bent surface collapses** to the surface before the bend, by a continuous map which fixes the
points outside the chart. -/
theorem exists_collapse (hb : IsBentSurface h h' ψ) : ∃ q : M → M,
    ContinuousOn q ({p | h' p ≤ 0} ∩ {p | 0 ≤ h' p}) ∧
      MapsTo q ({p | h' p ≤ 0} ∩ {p | 0 ≤ h' p}) ({p | h p ≤ 0} ∩ {p | 0 ≤ h p}) ∧
        ∀ p ∉ ψ.source, q p = p := by
  classical
  have hzero : ∀ {f : M → ℝ}, {p | f p ≤ 0} ∩ {p | 0 ≤ f p} = {p | f p = 0} := fun {f} =>
    Set.ext fun p => ⟨fun hp => le_antisymm hp.1 hp.2, fun hp => ⟨hp.le, hp.ge⟩⟩
  rw [hzero, hzero]
  set B : Set M := ψ.symm '' closedBall 0 60 with hB
  have h60 : closedBall (0 : Space) 60 ⊆ closedBall 0 128 :=
    closedBall_subset_closedBall (by norm_num)
  have hBs : B ⊆ ψ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact ψ.map_target (hb.closedBall_subset (h60 hy))
  have hBc : IsClosed B := ((isCompact_closedBall (0 : Space) 60).image_of_continuousOn
    (ψ.continuousOn_symm.mono (h60.trans hb.closedBall_subset))).isClosed
  have hflat : ∀ p ∈ B, h' p = 0 → 2048 ≤ ‖ψ p‖ ^ 2 → dilate 0 (ψ p) = ψ p := by
    rintro _ ⟨y, hy, rfl⟩ h0 hn
    have hy' := h60 hy
    rw [ψ.right_inv (hb.closedBall_subset hy')] at hn ⊢
    refine dilate_zero ((mem_bentLevel_iff_of_le hn).1 ?_)
    have h1 := hb.sign_bent y hy'
    rw [h0, sign_zero] at h1
    exact sign_eq_zero_iff.1 h1.symm
  have hd : ∀ y ∈ closedBall (0 : Space) 60, dilate 0 y ∈ closedBall (0 : Space) 128 := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy ⊢
    have h1 := norm_sq_le_of_level (.inr (dilate_mem_flatLevel 0 y)) (by
      rw [planeSq_dilate, Real.exp_zero, one_pow, one_mul]
      nlinarith [norm_sq_eq y, sq_nonneg (y 0), norm_nonneg y])
    nlinarith [norm_nonneg (dilate 0 y)]
  let q : M → M := fun p => if p ∈ B then ψ.symm (dilate 0 (ψ p)) else p
  have hq : ∀ p, h' p = 0 → p ∉ ψ.symm '' closedBall 0 50 → q p = p := fun p h0 hp => by
    by_cases hpB : p ∈ B
    · have h1 : 50 < ‖ψ p‖ := not_le.1 fun h2 =>
        hp ⟨ψ p, mem_closedBall_zero_iff.2 h2, ψ.left_inv (hBs hpB)⟩
      rw [show q p = _ from if_pos hpB, hflat p hpB h0 (by nlinarith), ψ.left_inv (hBs hpB)]
    · exact if_neg hpB
  refine ⟨q, fun p h0 => ?_, fun p h0 => ?_, fun p hp => if_neg fun h1 => hp (hBs h1)⟩
  · by_cases hp : p ∈ ψ.symm '' closedBall 0 50
    · have hps : p ∈ ψ.source ∧ ψ p ∈ ball (0 : Space) 60 := by
        obtain ⟨y, hy, rfl⟩ := hp
        have hy' := hb.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy)
        exact ⟨ψ.map_target hy', by
          rw [ψ.right_inv hy']
          exact closedBall_subset_ball (by norm_num) hy⟩
      have h1 : ContinuousAt (fun p => ψ.symm (dilate 0 (ψ p))) p :=
        ContinuousAt.comp (f := fun p => dilate 0 (ψ p))
          (ψ.continuousAt_symm (hb.closedBall_subset (hd _ (ball_subset_closedBall hps.2))))
          (continuous_dilate_zero.continuousAt.comp (ψ.continuousAt hps.1))
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [(ψ.isOpen_inter_preimage isOpen_ball).mem_nhds hps] with p' hp'
      exact (if_pos ⟨ψ p', ball_subset_closedBall hp'.2, ψ.left_inv hp'.1⟩).symm
    · have hc : IsClosed (ψ.symm '' closedBall (0 : Space) 50) :=
        ((isCompact_closedBall (0 : Space) 50).image_of_continuousOn (ψ.continuousOn_symm.mono
          ((closedBall_subset_closedBall (by norm_num)).trans hb.closedBall_subset))).isClosed
      refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (hq p h0 hp)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hp)]
        with p' h1 h2 using hq p' h1 h2
  · by_cases hp : p ∈ ψ.symm '' closedBall 0 50
    · obtain ⟨y, hy, rfl⟩ := hp
      have hy' : y ∈ closedBall (0 : Space) 60 := closedBall_subset_closedBall (by norm_num) hy
      rw [show q (ψ.symm y) = _ from if_pos ⟨y, hy', rfl⟩,
        ψ.right_inv (hb.closedBall_subset (h60 hy'))]
      show h _ = 0
      rw [← sign_eq_zero_iff, hb.sign_eq _ (hd y hy'), sign_eq_zero_iff]
      exact dilate_mem_flatLevel 0 y
    · rw [hq p h0 hp]
      show h p = 0
      by_cases hp' : p ∈ ψ.symm '' closedBall 0 64
      · obtain ⟨y, hy, rfl⟩ := hp'
        have hy' : y ∈ closedBall (0 : Space) 128 := closedBall_subset_closedBall (by norm_num) hy
        have h1 : 50 < ‖y‖ := not_le.1 fun h2 => hp ⟨y, mem_closedBall_zero_iff.2 h2, rfl⟩
        rw [← sign_eq_zero_iff, hb.sign_eq y hy', sign_eq_zero_iff]
        refine (mem_bentLevel_iff_of_le (by nlinarith)).1 ?_
        rw [mem_ofPred_eq, ← sign_eq_zero_iff, hb.sign_bent y hy'] at h0
        exact sign_eq_zero_iff.1 h0
      · rw [← sign_eq_zero_iff, ← hb.sign_out p hp', sign_eq_zero_iff]
        exact h0

end AdditionalLemmas.Hennings
