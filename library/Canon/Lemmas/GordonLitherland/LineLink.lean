/-
Compact sets of Euclidean 3-space that are straight lines in charts.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.Knot.SeifertNormal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Compact sets that are lines in charts are links

A compact subset of `ℝ³` which, near each of its points, is the line `y₀ = y₁ = 0` in some chart
is the image of a link.

## Main results

* `Knot.GordonLitherland.exists_link_of_lineCharts`: the link.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Knot.GordonLitherland

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **A compact set of lines is a link.** -/
theorem exists_link_of_lineCharts {K : Set E3} (hK : IsCompact K)
    (h : ∀ p ∈ K, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, p ∈ φ.source ∧
      ∀ q ∈ φ.source, (q ∈ K ↔ φ q 0 = 0 ∧ φ q 1 = 0)) :
    ∃ (m : ℕ) (c : Link (𝓡 3) E3 m), c.carrier = K := by
  refine BranchedCover.exists_link_of_immersion (ρ := fun x : E3 => x)
    ⟨hK, fun p hp => ?_⟩ contMDiff_id fun x => ?_
  · obtain ⟨φ, hφ, hpφ, hiff⟩ := h p hp
    obtain ⟨hp0, hp1⟩ := (hiff p hpφ).1 hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hpφ)
    set e : E3 := EuclideanSpace.single 2 1 with he
    have he1 : ‖e‖ = 1 := by simp [he]
    set s : ℝ := r / 2 with hs
    set line : ℝ → E3 := fun t => φ p + (s * Real.sin t) • e with hline
    have hmem : ∀ t, line t ∈ φ.target := fun t => hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he1, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hr)]
      nlinarith [Real.abs_sin_le_one t, abs_nonneg (Real.sin t)]
    have hsymm := contMDiffOn_symm_of_mem_maximalAtlas hφ
    rw [contMDiffOn_iff_contDiffOn] at hsymm
    have hγ : ContDiff ℝ ∞ fun t => φ.symm (line t) :=
      hsymm.comp_contDiff (contDiff_const.add
        ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)) hmem
    have hcoord : ∀ t, line t 0 = 0 ∧ line t 1 = 0 ∧ line t 2 = φ p 2 + s * Real.sin t :=
      fun t => by simp [hline, he, hp0, hp1]
    have hsin1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos
      (by linarith [Real.pi_gt_three])
    have hπ : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hmono : StrictMonoOn Real.sin (Icc (-1) 1) :=
      Real.strictMonoOn_sin.mono (Icc_subset_Icc (by linarith) hπ.le)
    refine ⟨φ.source ∩ φ ⁻¹' {y | |y 2 - φ p 2| < s * Real.sin 1}, fun t => φ.symm (line t),
      φ.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const),
      ⟨hpφ, by simpa [hs] using mul_pos (half_pos hr) hsin1⟩, contMDiff_iff_contDiff.2 hγ,
      fun t ht hzero => ?_, fun a ha b hb hab => ?_, ?_⟩
    · rw [mfderiv_eq_fderiv] at hzero
      have h1 : HasDerivAt (fun t => φ.symm (line t))
          (fderiv ℝ φ.symm (line t) ((s * Real.cos t) • e)) t := by
        have hl : HasDerivAt line ((s * Real.cos t) • e) t :=
          (((Real.hasDerivAt_sin t).const_mul s).smul_const e).const_add (φ p)
        exact (differentiableAt_chart_symm hφ (hmem t)).hasFDerivAt.comp_hasDerivAt t hl
      have hz : fderiv ℝ (fun t => φ.symm (line t)) t = (0 : ℝ →L[ℝ] E3) := hzero
      have h2 : fderiv ℝ φ.symm (line t) ((s * Real.cos t) • e) = 0 := by
        rw [← h1.deriv, ← fderiv_apply_one_eq_deriv, hz, zero_apply]
      have h3 := congrArg (fderiv ℝ φ (φ.symm (line t))) h2
      rw [map_zero] at h3
      have h4 := fderiv_chart_comp_symm hφ (φ.map_target (hmem t)) ((s * Real.cos t) • e)
      rw [φ.right_inv (hmem t)] at h4
      rw [h4, smul_eq_zero] at h3
      refine h3.elim (fun h => ?_) fun h => by simp [h] at he1
      exact mul_ne_zero (half_pos hr).ne' (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne' h
    · have h2 := congrArg (fun x => x 2) (φ.symm.injOn (hmem a) (hmem b) hab)
      simp only [(hcoord a).2.2, (hcoord b).2.2, add_right_inj] at h2
      exact hmono.injOn ha hb (mul_left_cancel₀ (half_pos hr).ne' h2)
    · apply Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        refine ⟨(hiff _ (φ.map_target (hmem t))).2 ?_, φ.map_target (hmem t), ?_⟩
        · rw [φ.right_inv (hmem t)]
          exact ⟨(hcoord t).1, (hcoord t).2.1⟩
        · rw [mem_preimage, φ.right_inv (hmem t), mem_ofPred_eq, (hcoord t).2.2,
            add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hr)]
          refine mul_lt_mul_of_pos_left (abs_lt.2 ⟨?_, ?_⟩) (half_pos hr)
          · rw [← Real.sin_neg]
            exact hmono (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self ht) ht.1
          · exact hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 (by norm_num)) ht.2
      · rintro q ⟨hqK, hq, hq2⟩
        obtain ⟨h0, h1⟩ := (hiff q hq).1 hqK
        rw [mem_preimage, mem_ofPred_eq] at hq2
        have hs0 : 0 < s := half_pos hr
        obtain ⟨t, ht, hte⟩ : (φ q 2 - φ p 2) / s ∈ Real.sin '' Ioo (-1 : ℝ) 1 := by
          refine intermediate_value_Ioo (by norm_num) Real.continuous_sin.continuousOn ?_
          rw [Real.sin_neg, mem_Ioo, lt_div_iff₀ hs0, div_lt_iff₀ hs0]
          constructor <;> nlinarith [abs_lt.1 hq2]
        refine ⟨t, ht, ?_⟩
        have : line t = φ q := by
          ext i
          fin_cases i
          · exact (hcoord t).1.trans h0.symm
          · exact (hcoord t).2.1.trans h1.symm
          · rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, (hcoord t).2.2, hte,
              mul_div_cancel₀ _ hs0.ne']
            ring
        simp [this, φ.left_inv hq]
  · rw [mfderiv_eq_fderiv, fderiv_fun_id]
    exact Function.injective_id

end Knot.GordonLitherland
