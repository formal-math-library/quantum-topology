/-
A product structure about a regular level which is a plane far away.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The band about a regular level

A function on three-space which is the last coordinate outside a ball and regular on its zero
level increases with unit speed along a flow near that level; far away the flow is the
translation.

## Main results

* `HandleCalculus.exists_levelBand`: the flow.
-/

open Set Filter Metric InnerProductSpace
open scoped ContDiff Gradient Topology NNReal

noncomputable section

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **The band about the level.** -/
theorem exists_levelBand {G : E3 → ℝ} (hG : ContDiff ℝ ∞ G) {R : ℝ}
    (hout : ∀ q, R ≤ ‖q‖ → G q = q 2) (hreg : ∀ q, G q = 0 → fderiv ℝ G q ≠ 0) :
    ∃ (δ : ℝ) (Φ : ℝ → E3 → E3), 0 < δ ∧ ContDiff ℝ ∞ (fun p : ℝ × E3 => Φ p.1 p.2) ∧
      (∀ q, Φ 0 q = q) ∧ (∀ s t q, Φ (s + t) q = Φ s (Φ t q)) ∧
      (∀ s q, |G q| ≤ δ → |G q + s| ≤ δ → G (Φ s q) = G q + s) ∧
      ∀ s q, R + 3 * δ ≤ ‖q‖ → |q 2| ≤ δ → |q 2 + s| ≤ δ →
        Φ s q = q + s • EuclideanSpace.single 2 1 := by
  set P : E3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3) with hP
  set e : E3 := EuclideanSpace.single 2 1 with he
  have hPe : (toDual ℝ E3).symm P = e := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    ext v
    simp [he, hP, PiLp.inner_apply, PiLp.single_apply]
  have hfar : ∀ q, R < ‖q‖ → fderiv ℝ G q = P := fun q hq => by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun q : E3 => P q)
      (((continuous_norm.tendsto q).eventually (eventually_gt_nhds hq)).mono
        fun x hx => hout x hx.le)]
    exact P.fderiv
  -- no critical value near zero
  have hd : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  obtain ⟨δ, hδ, hband⟩ : ∃ δ > 0, ∀ q, |G q| ≤ 2 * δ → fderiv ℝ G q ≠ 0 := by
    have hK : IsCompact {q | fderiv ℝ G q = 0} :=
      (isCompact_closedBall (0 : E3) R).of_isClosed_subset
        (isClosed_eq hd continuous_const) fun q hq =>
          mem_closedBall_zero_iff.2 (not_lt.1 fun h => by
          have h2 := congrArg (fun L : E3 →L[ℝ] ℝ => L e) ((hfar q h).symm.trans hq)
          simp [he, hP] at h2)
    rcases ({q | fderiv ℝ G q = 0} : Set E3).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q _ hq => (h ▸ notMem_empty q : q ∉ {q | fderiv ℝ G q = 0}) hq⟩
    · obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn h (continuous_abs.comp hG.continuous).continuousOn
      have hm' : 0 < |G m| := abs_pos.2 fun h0 => hreg m h0 hm
      refine ⟨|G m| / 4, by positivity, fun q hq hq' => ?_⟩
      have : |G m| ≤ |G q| := hmin hq'
      linarith
  let ρ : ContDiffBump (0 : ℝ) := ⟨δ, 3 * δ / 2, hδ, by linarith⟩
  set N : E3 → E3 := fun q => (toDual ℝ E3).symm (fderiv ℝ G q)
  have hN : ContDiff ℝ ∞ N := (toDual ℝ E3).symm.contDiff.comp (hG.fderiv_right (by simp))
  have hNG : ∀ q, fderiv ℝ G q (N q) = ‖N q‖ ^ 2 := fun q => by
    rw [← real_inner_self_eq_norm_sq]
    exact toDual_symm_apply.symm
  set v : E3 → E3 := fun q => (ρ (G q) * (‖N q‖ ^ 2)⁻¹) • N q with hv
  have hvz : ∀ q, 3 * δ / 2 ≤ |G q| → v q = 0 := fun q hq => by
    have h : ρ (G q) = 0 := ρ.zero_of_le_dist (by simpa [Real.dist_eq] using hq)
    simp [hv, h]
  have hvs : ContDiff ℝ ∞ v := contDiff_iff_contDiffAt.2 fun q => by
    rcases eq_or_ne (fderiv ℝ G q) 0 with h0 | h0
    · refine contDiffAt_const (c := (0 : E3)) |>.congr_of_eventuallyEq ?_
      have hlt : 3 * δ / 2 < |G q| := by
        by_contra h
        exact hband q (by linarith [not_lt.1 h]) h0
      filter_upwards [((continuous_abs.comp hG.continuous).tendsto q).eventually
        (eventually_gt_nhds hlt)] with x hx
      exact hvz x (le_of_lt hx)
    · have : ‖N q‖ ^ 2 ≠ 0 := by simpa [N] using h0
      exact (((ρ.contDiff.comp hG).contDiffAt).mul ((hN.norm_sq ℝ).contDiffAt.inv this)).smul
        hN.contDiffAt
  have hdv : ∀ q, fderiv ℝ G q (v q) = ρ (G q) := fun q => by
    rcases eq_or_ne (fderiv ℝ G q) 0 with h0 | h0
    · have h : ρ (G q) = 0 := ρ.zero_of_le_dist <| by
        by_contra h
        rw [Real.dist_eq, sub_zero, not_le] at h
        change |G q| < 3 * δ / 2 at h
        exact hband q (by linarith) h0
      simp [h0, h]
    · have : ‖N q‖ ^ 2 ≠ 0 := by simpa [N] using h0
      rw [hv, map_smul, hNG, smul_eq_mul, mul_assoc, inv_mul_cancel₀ this, mul_one]
  -- far away the field is the cut off unit field
  set v₀ : E3 → E3 := fun q => ρ (q 2) • e with hv₀
  have hvfar : ∀ q, R < ‖q‖ → v q = v₀ q := fun q hq => by
    have hNe : N q = e := by simp only [N, hfar q hq, hPe]
    have : ‖e‖ = 1 := by simp [he]
    simp [hv, hv₀, hNe, this, hout q hq.le]
  have hv₀s : ContDiff ℝ ∞ v₀ := (ρ.contDiff.comp P.contDiff).smul contDiff_const
  have hdiff : HasCompactSupport (v - v₀) := HasCompactSupport.intro
    (isCompact_closedBall (0 : E3) R) fun q hq => by
      rw [Pi.sub_apply, hvfar q (by simpa using hq), sub_self]
  obtain ⟨K₁, C₁, hK₁, hC₁⟩ := SmoothFlow.exists_lipschitzWith_bound
    ((hvs.sub hv₀s).of_le (by simp)) hdiff
  obtain ⟨Kρ, hKρ⟩ := (ρ.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport
    ρ.hasCompactSupport one_ne_zero
  have hK₀ : LipschitzWith (1 * (Kρ * ‖P‖₊)) v₀ := by
    have h1 : LipschitzWith 1 fun r : ℝ => r • e := LipschitzWith.of_dist_le_mul fun r r' => by
      have : ‖e‖ = 1 := by simp [he]
      rw [dist_eq_norm, ← sub_smul, norm_smul, this, mul_one, NNReal.coe_one, one_mul]
      exact le_of_eq (Real.norm_eq_abs _)
    exact h1.comp (hKρ.comp P.lipschitz)
  have hvK : LipschitzWith (K₁ + 1 * (Kρ * ‖P‖₊)) v := by
    simpa using (hK₁.add hK₀)
  have hvC : ∀ q, ‖v q‖ ≤ ((C₁ + 1 : ℝ≥0) : ℝ) := fun q => by
    have h2 : ‖v₀ q‖ ≤ 1 := by
      simp [hv₀, he, norm_smul, abs_of_nonneg ρ.nonneg, ρ.le_one]
    calc ‖v q‖ = ‖(v - v₀) q + v₀ q‖ := by simp
      _ ≤ _ := norm_add_le_of_le (hC₁ q) h2
      _ = _ := by simp
  obtain ⟨Φ, hΦ, h0, hder, hadd⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hvs hvK hvC
  have hρ1 : ∀ r, |r| ≤ δ → ρ r = 1 := fun r hr => ρ.one_of_mem_closedBall (by simpa using hr)
  have hseg : ∀ r s : ℝ, |r| ≤ δ → |r + s| ≤ δ → ∀ τ ∈ Icc (0 : ℝ) 1, |r + τ * s| ≤ δ :=
    fun r s hr hs τ hτ => by
      rw [abs_le] at hr hs ⊢
      constructor <;> nlinarith [hτ.1, hτ.2]
  -- a solution of the scaled equation on the unit interval is determined by its start
  have huniq : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E → E) (K : ℝ≥0),
      LipschitzWith K u → ∀ (s : ℝ) (f g : ℝ → E),
      (∀ τ, HasDerivAt f (s • u (f τ)) τ) → (∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt g (s • u (g τ)) τ) →
      f 0 = g 0 → f 1 = g 1 := fun u K hu s f g hf hg h => by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ x => s • u x) (K := ‖s‖₊ * K)
      (s := fun _ => univ) (fun _ _ => ?_) (fun τ _ => (hf τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hf τ).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun τ hτ => (hg τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hg τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) (fun _ _ => mem_univ _) h
      (right_mem_Icc.2 zero_le_one)
    exact (LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_smul₀, NNReal.coe_mul, coe_nnnorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hu.dist_le_mul x y) (norm_nonneg s)).lipschitzOnWith
  have horb : ∀ s q τ, HasDerivAt (fun τ => Φ (τ * s) q) (s • v (Φ (τ * s) q)) τ := fun s q τ => by
    simpa [Function.comp_def] using (hder (τ * s) q).scomp τ ((hasDerivAt_id τ).mul_const s)
  refine ⟨δ, Φ, hδ, hΦ, h0, hadd, fun s q hq hs => ?_, fun s q hq hq2 hs => ?_⟩
  · have h := huniq (fun r => ρ r) Kρ hKρ s (fun τ => G (Φ (τ * s) q)) (fun τ => G q + τ * s)
      (fun τ => by
        have := ((hG.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt τ (horb s q τ)
        simpa [map_smul, hdv, Function.comp_def] using this)
      (fun τ hτ => by
        rw [hρ1 _ (hseg _ s hq hs τ hτ), smul_eq_mul, mul_one]
        simpa using ((hasDerivAt_id τ).mul_const s).const_add (G q))
      (by simp [h0])
    simpa using h
  · have h := huniq v _ hvK s (fun τ => Φ (τ * s) q) (fun τ => q + (τ * s) • e) (horb s q)
      (fun τ hτ => by
        have hτs : ‖(τ * s) • e‖ ≤ 2 * δ := by
          rw [norm_smul, show ‖e‖ = 1 by simp [he], mul_one, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hτ.1]
          have hs' : |s| ≤ 2 * δ := by
            rw [show s = (q 2 + s) - q 2 by ring]
            linarith [abs_sub (q 2 + s) (q 2)]
          nlinarith [hτ.2, abs_nonneg s]
        have hn : R < ‖q + (τ * s) • e‖ := by
          have := norm_sub_le (q + (τ * s) • e) ((τ * s) • e)
          rw [add_sub_cancel_right] at this
          linarith
        have h2 : (q + (τ * s) • e) 2 = q 2 + τ * s := by simp [he]
        have : v (q + (τ * s) • e) = e := by
          rw [hvfar _ hn, hv₀]
          simp only [h2, hρ1 _ (hseg _ s hq2 hs τ hτ), one_smul]
        rw [this]
        simpa using (((hasDerivAt_id τ).mul_const s).smul_const e).const_add q)
      (by simp [h0])
    simpa using h

end HandleCalculus

end
