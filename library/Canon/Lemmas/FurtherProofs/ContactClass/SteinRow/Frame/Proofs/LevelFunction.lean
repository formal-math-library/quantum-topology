/-
A function with the surface of a tube with tunnels as zero level.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.SurfaceCollar

/-!
# The level function of a tube with tunnels

The surface of a tube with tunnels that has a collar is the zero level of a smooth function without
critical points on it, which is negative on the open exterior and positive inside.

## Main results

* `FurtherProofs.ContactClass.exists_levelFunction`: the function.
-/

open Set Filter Function Topology FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Diag
open Manifold3.TunnelFilling
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y} {t : ℕ} {φ : Fin t → E3 → Y}
  {T : Knot.Tube K} {X : Type} [TopologicalSpace X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

/-- **The level function.** -/
theorem exists_levelFunction (h : SurfaceCollar oY T φ oX C) :
    ∃ k : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k ∧ (∀ y, k y < 0 ↔ y ∉ tunnelBody T φ) ∧
      (∀ y, k y ≤ 0 ↔ y ∈ tunnelExterior T φ) ∧
      ∀ y, k y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k y ≠ 0 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun u => Real.smoothTransition (u + 1 / 2) - 1 / 2 := ⟨_, rfl⟩
  have hgs : ContDiff ℝ ∞ g :=
    hg ▸ (Real.smoothTransition.contDiff.comp (by fun_prop)).sub contDiff_const
  have hneg : ∀ u, g u < 0 ↔ u < 0 := fun u => by
    rw [hg, sub_neg]
    refine ⟨fun h1 => ?_, fun h1 => Real.smoothTransition_lt_half
        (lt_sub_iff_add_lt.1 (h1.trans_le (by norm_num)))⟩
    by_contra! h2
    rcases h2.eq_or_lt with h3 | h3
    · rw [← h3, zero_add, Real.smoothTransition_half] at h1
      exact lt_irrefl _ h1
    · exact (Real.half_lt_smoothTransition (x := u + 1 / 2) (lt_add_of_pos_left _ h3)).not_gt h1
  have hnonpos : ∀ u, g u ≤ 0 ↔ u ≤ 0 := fun u => by
    rw [hg, sub_nonpos]
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · by_contra! h2
      exact (Real.half_lt_smoothTransition (x := u + 1 / 2) (lt_add_of_pos_left _ h2)).not_ge h1
    · rcases h1.eq_or_lt with rfl | h3
      · rw [zero_add, Real.smoothTransition_half]
      · exact (Real.smoothTransition_lt_half (lt_sub_iff_add_lt.1 (h3.trans_le (by norm_num)))).le
  -- the function
  obtain ⟨c, hc⟩ : ∃ c : Y → ℝ, c = fun y => if y ∈ tunnelBody T φ then 1 / 2 else -(1 / 2) :=
    ⟨_, rfl⟩
  obtain ⟨k, hkC, hkc⟩ : ∃ k : Y → ℝ, (∀ z, k (C z) = g z.2) ∧ ∀ y ∉ range C, k y = c y :=
    ⟨fun y => if hy : ∃ z, C z = y then g hy.choose.2 else c y, fun z => by
      have hz : ∃ z', C z' = C z := ⟨z, rfl⟩
      exact (dif_pos hz).trans (by rw [h.injective hz.choose_spec]), fun y hy => dif_neg hy⟩
  have hkc' : ∀ y ∉ C '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2)), k y = c y := fun y hy => by
    by_cases h1 : y ∈ range C
    · obtain ⟨⟨x, u⟩, rfl⟩ := h1
      have h2 : u ∉ Icc (-(1 / 2) : ℝ) (1 / 2) := fun h2 => hy ⟨_, ⟨mem_univ x, h2⟩, rfl⟩
      rw [hkC, hc, hg]
      simp only [h.mem_body_iff]
      rcases lt_or_ge u 0 with h3 | h3
      · rw [if_neg h3.not_ge, Real.smoothTransition.zero_of_nonpos, zero_sub]
        by_contra! h4
        exact h2 ⟨neg_le_iff_add_nonneg.2 h4.le, h3.le.trans (by norm_num)⟩
      · rw [if_pos h3, Real.smoothTransition.one_of_one_le]
        · norm_num
        · by_contra! h4
          exact h2 ⟨le_trans (by norm_num) h3, by linarith⟩
    · exact hkc y h1
  have hfr : ∀ y ∉ range C, y ∉ frontier (tunnelBody T φ) := fun y hy hy' => by
    rw [← h.range_level] at hy'
    obtain ⟨x, rfl⟩ := hy'
    exact hy (mem_range_self _)
  have hcc : ∀ y ∉ range C, ∀ᶠ y' in 𝓝 y, c y' = c y := fun y hy => by
    have h1 := hfr y hy
    rw [hc]
    by_cases h2 : y ∈ tunnelBody T φ
    · have h3 : tunnelBody T φ ∈ 𝓝 y := by
        rw [← mem_interior_iff_mem_nhds]
        by_contra h4
        exact h1 ⟨subset_closure h2, h4⟩
      filter_upwards [h3] with y' hy'
      simp only [if_pos hy', if_pos h2]
    · have h3 : (tunnelBody T φ)ᶜ ∈ 𝓝 y := by
        rw [← mem_interior_iff_mem_nhds, interior_compl]
        exact fun h4 => h1 ⟨h4, fun h5 => h2 (interior_subset h5)⟩
      filter_upwards [h3] with y' hy'
      simp only [if_neg hy', if_neg h2]
  have hks : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := fun y => by
    by_cases hy : y ∈ range C
    · obtain ⟨q, rfl⟩ := hy
      have hq := h.isLocalDiffeomorph q
      have h2 : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) ∞ fun q : X × ℝ => g q.2 :=
        hgs.contMDiff.comp contMDiff_snd
      refine (h2.contMDiffAt.comp (C q) hq.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source] with y' hy'
      conv_lhs => rw [← hq.localInverse_right_inv hy', hkC]
      rfl
    · have hcl : IsClosed (C '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))) :=
        ((isCompact_univ.prod isCompact_Icc).image
          h.isLocalDiffeomorph.contMDiff.continuous).isClosed
      refine (contMDiffAt_const (c := c y)).congr_of_eventuallyEq ?_
      filter_upwards [hcc y hy, hcl.isOpen_compl.mem_nhds fun h1 => hy (image_subset_range _ _ h1)]
        with y' h1 h2
      rw [hkc' y' h2, h1]
  refine ⟨k, hks, fun y => ?_, fun y => ?_, fun y hy h0 => ?_⟩
  · by_cases hy : y ∈ range C
    · obtain ⟨⟨x, u⟩, rfl⟩ := hy
      rw [hkC, hneg, h.mem_body_iff, not_le]
    · rw [hkc y hy, hc]
      simp only
      split_ifs with h1 <;> simp [h1]
  · by_cases hy : y ∈ range C
    · obtain ⟨⟨x, u⟩, rfl⟩ := hy
      rw [hkC, hnonpos, h.mem_exterior_iff]
    · have h1 := hfr y hy
      rw [hkc y hy, hc, tunnelExterior, closure_compl, mem_compl_iff]
      simp only
      split_ifs with h2
      · refine iff_of_false (by norm_num) fun h3 => h1 ⟨subset_closure h2, h3⟩
      · exact iff_of_true (by norm_num) fun h3 => h2 (interior_subset h3)
  · by_cases hy' : y ∈ range C
    · obtain ⟨⟨x, u⟩, rfl⟩ := hy'
      rw [hkC] at hy
      obtain rfl : u = 0 := le_antisymm ((hnonpos u).1 hy.le)
        (not_lt.1 fun h1 => ((hneg u).2 h1).ne hy)
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => C (x, u)) 0 :=
        (h.isLocalDiffeomorph.contMDiff.comp
          (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
      have h2 := ((hks.mdifferentiableAt (by simp)).hasMFDerivAt (x := C (x, 0))).comp 0
        h1.hasMFDerivAt
      rw [h0, ContinuousLinearMap.zero_comp] at h2
      have h3 : HasDerivAt g 2 0 := by
        have h4 : HasDerivAt Real.smoothTransition 2 (0 + 1 / 2) := by
          rw [zero_add]
          exact Real.smoothTransition_hasDerivAt_half
        rw [hg]
        exact (h4.comp_add_const 0 (1 / 2)).sub_const (1 / 2)
      have h4 : HasFDerivAt g (0 : ℝ →L[ℝ] ℝ) 0 := by
        have h5 : k ∘ (fun u : ℝ => C (x, u)) = g := funext fun u => hkC (x, u)
        rw [h5] at h2
        exact h2.hasFDerivAt
      have h5 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (h3.hasFDerivAt.unique h4)
      norm_num at h5
    · rw [hkc y hy', hc] at hy
      simp only at hy
      split_ifs at hy <;> norm_num at hy

end FurtherProofs.ContactClass
