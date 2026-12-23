/-
Webs without vertices are links.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.FurtherProofs.TightWeb.Web
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Webs without vertices

A web without vertices in a closed manifold consists of finitely many circles.

## Main result

* `FurtherProofs.TightWeb.IsWeb.exists_link`
-/

open scoped Manifold ContDiff
open Set

namespace FurtherProofs.TightWeb

variable {N : Type*} [TopologicalSpace N] [CompactSpace N] [ChartedSpace Space N] {L : Set N}

/-- A web without vertices is near each of its points a smooth arc. -/
private theorem IsWeb.isSmoothCurves (h : IsWeb L ∅) : BranchedCover.IsSmoothCurves (𝓡 3) L where
  isCompact := h.isClosed.isCompact
  exists_arc x hx := by
    obtain ⟨φ, hxφ, hφx, hφ, hφ', hL⟩ := h.exists_lineChart x ⟨hx, notMem_empty x⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target 0 (hφx ▸ φ.map_source hxφ)
    let α (t : ℝ) : Space := (ε / 2 * Real.arctan t) • EuclideanSpace.single 0 1
    have hα0 (t : ℝ) : α t 0 = ε / 2 * Real.arctan t := by simp [α]
    have hα (t : ℝ) : α t ∈ φ.target := hball <| by
      rw [mem_ball_zero_iff, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hε)]
      have h1 : |Real.arctan t| < 2 := abs_lt.2
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_le_four],
          by linarith [Real.arctan_lt_pi_div_two t, Real.pi_le_four]⟩
      nlinarith
    have hαs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ α :=
      ((contDiff_const.mul Real.contDiff_arctan).smul contDiff_const).contMDiff
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => φ.symm (α t) := hφ'.comp_contMDiff hαs hα
    have hinj {s t : ℝ} (hst : φ.symm (α s) = φ.symm (α t)) : s = t := by
      have h1 := congrArg (fun v : Space => v 0) (φ.symm.injOn (hα s) (hα t) hst)
      simp only [hα0] at h1
      exact Real.arctan_injective (mul_left_cancel₀ (half_pos hε).ne' h1)
    refine ⟨φ.source ∩ φ ⁻¹' {v | |v 0| < ε / 2 * (Real.pi / 4)}, fun t => φ.symm (α t),
      φ.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const),
      ⟨hxφ, by simpa [hφx] using mul_pos (half_pos hε) (by positivity)⟩, hγ, fun t _ h0 => ?_,
      fun s _ t _ hst => hinj hst, ?_⟩
    · have h1 : φ ∘ (fun t => φ.symm (α t)) = α := funext fun s => φ.right_inv (hα s)
      have h2 := mfderiv_comp t ((hφ.contMDiffAt (φ.open_source.mem_nhds
        (φ.map_target (hα t)))).mdifferentiableAt (by simp)) ((hγ t).mdifferentiableAt (by simp))
      rw [h1, h0, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at h2
      have h3 : deriv α t = 0 := by
        rw [← fderiv_apply_one_eq_deriv, h2]
        rfl
      rw [(((Real.hasDerivAt_arctan t).const_mul (ε / 2)).smul_const _).deriv, smul_eq_zero] at h3
      exact h3.elim (fun h3 => absurd h3 (by positivity)) fun h3 => by simp at h3
    · have harc {s : ℝ} : s ∈ Ioo (-1 : ℝ) 1 ↔ |Real.arctan s| < Real.pi / 4 := by
        rw [abs_lt, ← Real.arctan_one, ← Real.arctan_neg, Real.arctan_strictMono.lt_iff_lt,
          Real.arctan_strictMono.lt_iff_lt, mem_Ioo]
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨s, hs, rfl⟩
        have h1 := φ.map_target (hα s)
        have h2 := φ.right_inv (hα s)
        refine ⟨(hL _ h1).2 (by rw [h2]; simp [α]), h1, ?_⟩
        rw [mem_preimage, h2, mem_ofPred_eq, hα0, abs_mul, abs_of_pos (half_pos hε)]
        exact mul_lt_mul_of_pos_left (harc.1 hs) (half_pos hε)
      · obtain ⟨hyL, hyφ, hy0⟩ := hy
        obtain ⟨h1, h2⟩ := (hL y hyφ).1 hyL
        rw [mem_preimage, mem_ofPred_eq] at hy0
        set u := φ y 0 / (ε / 2)
        have hu : |u| < Real.pi / 4 := by
          rw [abs_div, abs_of_pos (half_pos hε), div_lt_iff₀ (half_pos hε), mul_comm]
          exact hy0
        have htan : Real.arctan (Real.tan u) = u := Real.arctan_tan
          (by linarith [(abs_lt.1 hu).1, Real.pi_pos]) (by linarith [(abs_lt.1 hu).2, Real.pi_pos])
        refine ⟨Real.tan u, harc.2 (by rwa [htan]), ?_⟩
        have h3 : α (Real.tan u) = φ y := by
          ext i
          fin_cases i
          · exact (hα0 _).trans (by rw [htan]; exact mul_div_cancel₀ _ (half_pos hε).ne')
          · simpa [α] using h1.symm
          · simpa [α] using h2.symm
        show φ.symm (α (Real.tan u)) = y
        rw [h3, φ.left_inv hyφ]

/-- **A web without vertices** is a link. -/
theorem IsWeb.exists_link [T2Space N] [IsManifold (𝓡 3) ∞ N] (h : IsWeb L ∅) :
    ∃ K : Knot.Link (𝓡 3) N (Nat.card (ConnectedComponents L)), K.carrier = L := by
  obtain ⟨m, K, rfl⟩ := h.isSmoothCurves.exists_link
  rw [K.card_connectedComponents_carrier]
  exact ⟨K, rfl⟩

end FurtherProofs.TightWeb
