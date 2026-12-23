/-
Half turns of the disc round the places of parallels.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Half turns round the places of parallels

Small discs round the real places `copyRadius j` of the parallels are disjoint and lie in the unit
disc.  Turning those of the first `N` places by the angle `π s` near their centres gives a
supported family of the disc that fixes every place and ends at the point reflection in each of
the first `N`.

## Main results

* `Lasagna.exists_placeTurns`: the families.
-/

open scoped ContDiff Topology
open Set Metric Filter Function

noncomputable section

namespace Lasagna

/-- The radius of the small disc round the place of the parallel `j`. -/
private def placeGap (j : ℕ) : ℝ := 1 / (2 * (j + 2) * (j + 3))

private theorem placeGap_pos (j : ℕ) : 0 < placeGap j := by rw [placeGap]; positivity

/-- The discs round two places do not meet. -/
private theorem eq_of_near {j l : ℕ} {w : ℂ} (hj : ‖w - copyRadius j‖ < placeGap j)
    (hl : ‖w - copyRadius l‖ < placeGap l) : j = l := by
  wlog h : j ≤ l generalizing j l
  · exact (this hl hj (le_of_not_ge h)).symm
  by_contra hne
  have hjl : (j : ℝ) + 1 ≤ l := by exact_mod_cast lt_of_le_of_ne h hne
  have hgap : placeGap l ≤ placeGap j := by
    rw [placeGap, placeGap]
    gcongr
  have hstep : copyRadius j + 2 * placeGap j ≤ copyRadius l := by
    have hj3 : copyRadius j + 2 * placeGap j = ((j : ℝ) + 2) / ((j : ℝ) + 3) := by
      rw [copyRadius, placeGap]
      field_simp
      ring
    rw [hj3, copyRadius, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hd : ‖((copyRadius l : ℂ)) - copyRadius j‖ = copyRadius l - copyRadius j := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg]
    linarith [(placeGap_pos j).le]
  have htri := norm_sub_le_norm_sub_add_norm_sub (copyRadius l : ℂ) w (copyRadius j : ℂ)
  rw [hd, norm_sub_rev (copyRadius l : ℂ) w] at htri
  linarith

/-- The discs lie in the unit disc. -/
private theorem mem_ball_of_near {j : ℕ} {w : ℂ} (hj : ‖w - copyRadius j‖ ≤ placeGap j) :
    w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  have hpos := Strand.copyRadius_pos j
  have h1 : copyRadius j + placeGap j < 1 := by
    have hj3 : copyRadius j + 2 * placeGap j = ((j : ℝ) + 2) / ((j : ℝ) + 3) := by
      rw [copyRadius, placeGap]
      field_simp
      ring
    have : ((j : ℝ) + 2) / ((j : ℝ) + 3) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith [placeGap_pos j]
  calc ‖w‖ ≤ ‖(copyRadius j : ℂ)‖ + ‖w - copyRadius j‖ := norm_le_norm_add_norm_sub' w _
    _ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]; linarith

/-- The share of the half turn at a point of the disc round the place `j`. -/
private def placeBump (j : ℕ) (w : ℂ) : ℝ :=
  Real.smoothTransition (2 - 2 * (‖w - copyRadius j‖ ^ 2 / placeGap j ^ 2))

private theorem placeBump_eq_zero {j : ℕ} {w : ℂ} (h : ¬ ‖w - copyRadius j‖ < placeGap j) :
    placeBump j w = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 1 ≤ ‖w - copyRadius j‖ ^ 2 / placeGap j ^ 2 := by
    rw [one_le_div (pow_pos (placeGap_pos j) 2)]
    exact pow_le_pow_left₀ (placeGap_pos j).le (not_lt.1 h) 2
  linarith

/-- The discs of the first `N` places turned by `π s` at their centres. -/
private def placeTurn (N : ℕ) (s : ℝ) (w : ℂ) : ℂ :=
  w + ∑ j ∈ Finset.range N, (Complex.exp ((Real.pi * s * placeBump j w : ℝ) * Complex.I) - 1) *
    (w - copyRadius j)

private theorem placeTurn_of_near {N j : ℕ} (hjN : j < N) (s : ℝ) {w : ℂ}
    (h : ‖w - copyRadius j‖ < placeGap j) : placeTurn N s w =
      copyRadius j + Complex.exp ((Real.pi * s * placeBump j w : ℝ) * Complex.I) *
        (w - copyRadius j) := by
  rw [placeTurn, Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hjN) fun l _ hl => by
    rw [placeBump_eq_zero fun hl' => hl (eq_of_near hl' h)]
    simp]
  ring

private theorem placeTurn_of_far {N : ℕ} (s : ℝ) {w : ℂ}
    (h : ∀ j < N, ¬ ‖w - copyRadius j‖ < placeGap j) : placeTurn N s w = w := by
  rw [placeTurn, Finset.sum_eq_zero fun j hj => by
    rw [placeBump_eq_zero (h j (Finset.mem_range.1 hj))]
    simp]
  simp

private theorem placeTurn_neg (N : ℕ) (s : ℝ) (w : ℂ) :
    placeTurn N (-s) (placeTurn N s w) = w := by
  by_cases h : ∃ j < N, ‖w - copyRadius j‖ < placeGap j
  · obtain ⟨j, hj, hw⟩ := h
    rw [placeTurn_of_near hj s hw]
    set u := Complex.exp ((Real.pi * s * placeBump j w : ℝ) * Complex.I) with hu
    have hn : ‖(copyRadius j : ℂ) + u * (w - copyRadius j) - copyRadius j‖ =
        ‖w - copyRadius j‖ := by
      rw [add_sub_cancel_left, norm_mul, hu, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hb : placeBump j ((copyRadius j : ℂ) + u * (w - copyRadius j)) = placeBump j w := by
      rw [placeBump, placeBump, hn]
    rw [placeTurn_of_near hj (-s) (hn.trans_lt hw), hb, add_sub_cancel_left, ← mul_assoc, hu,
      ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    simp
  · push Not at h
    rw [placeTurn_of_far s fun j hj => not_lt.2 (h j hj),
      placeTurn_of_far (-s) fun j hj => not_lt.2 (h j hj)]

private theorem contDiff_placeTurn (N : ℕ) : ContDiff ℝ ∞ (uncurry (placeTurn N)) := by
  refine contDiff_snd.add (ContDiff.sum fun j _ => ?_)
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 - (copyRadius j : ℂ) :=
    contDiff_snd.sub contDiff_const
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.pi * p.1 * placeBump j p.2 :=
    (contDiff_const.mul contDiff_fst).mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (((contDiff_norm_sq ℝ).comp hd).div_const _))))
  exact ((Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hb).mul contDiff_const)).sub
    contDiff_const).mul hd

private theorem isSupportedFamily_placeTurn (N : ℕ) :
    Manifold.IsSupportedFamily (ball (0 : ℂ) 1) (placeTurn N) := by
  refine ⟨contDiff_placeTurn N, fun w => by simp [placeTurn],
    ⟨fun s w => placeTurn N (-s) w,
      (contDiff_placeTurn N).comp (contDiff_fst.neg.prodMk contDiff_snd),
      fun s w => ⟨placeTurn_neg N s w, by simpa using placeTurn_neg N (-s) w⟩⟩,
    ⋃ j : Fin N, closedBall (copyRadius j : ℂ) (placeGap j),
    isCompact_iUnion fun j => isCompact_closedBall _ _, iUnion_subset fun j w hw =>
      mem_ball_of_near (mem_closedBall_iff_norm.1 hw), fun s w hw => placeTurn_of_far s fun j hj h =>
      hw (mem_iUnion.2 ⟨⟨j, hj⟩, mem_closedBall_iff_norm.2 h.le⟩)⟩

/-- **Half turns round the places.**  Supported families of the disc that fix the places, end at
the point reflections near the first `N` of them and do not depend on `N` there. -/
theorem exists_placeTurns : ∃ ρ : ℕ → ℝ → ℂ → ℂ, ∀ N : ℕ,
    Manifold.IsSupportedFamily (ball (0 : ℂ) 1) (ρ N) ∧
    (∀ (s : ℝ) (j : ℕ), ρ N s (copyRadius j) = copyRadius j) ∧
    ∀ j < N, (ρ N 1 =ᶠ[𝓝 (copyRadius j : ℂ)] fun w => 2 * copyRadius j - w) ∧
      ∀ N', N ≤ N' → ∀ᶠ w in 𝓝 (copyRadius j : ℂ), ∀ s, ρ N' s w = ρ N s w := by
  refine ⟨placeTurn, fun N => ⟨isSupportedFamily_placeTurn N, fun s j => ?_, fun j hj => ⟨?_, ?_⟩⟩⟩
  · by_cases h : ∃ l < N, ‖(copyRadius j : ℂ) - copyRadius l‖ < placeGap l
    · obtain ⟨l, hl, hw⟩ := h
      obtain rfl : l = j := eq_of_near hw (by simp [placeGap_pos])
      rw [placeTurn_of_near hl s hw]
      simp
    · push Not at h
      exact placeTurn_of_far s fun l hl => not_lt.2 (h l hl)
  · filter_upwards [ball_mem_nhds (copyRadius j : ℂ)
      (show 0 < placeGap j / 2 from half_pos (placeGap_pos j))] with w hw
    rw [mem_ball_iff_norm] at hw
    have hb : placeBump j w = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have : ‖w - copyRadius j‖ ^ 2 / placeGap j ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (pow_pos (placeGap_pos j) 2)]
        nlinarith [norm_nonneg (w - copyRadius j)]
      linarith
    rw [placeTurn_of_near hj 1 (by linarith [placeGap_pos j]), hb, mul_one, mul_one,
      Complex.exp_pi_mul_I]
    ring
  · intro N' hN'
    filter_upwards [ball_mem_nhds (copyRadius j : ℂ) (placeGap_pos j)] with w hw s
    rw [mem_ball_iff_norm] at hw
    rw [placeTurn_of_near hj s hw, placeTurn_of_near (hj.trans_le hN') s hw]

end Lasagna

end
