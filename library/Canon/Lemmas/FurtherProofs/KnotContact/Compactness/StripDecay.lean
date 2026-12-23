/-
Exponential decay at the ends of a strip, for functions of maps that decay.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.EndDecay
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Decay at the end of a strip

A map that is exponentially small at an end of the strip, and has bounded derivatives there, decays
exponentially with all derivatives.  So a smooth function of a map that decays, which may depend on
the height in the strip, decays if it vanishes with that map.

## Main results

* `KnotContact.isExpDecaying_of_strip`: decay from bounded derivatives.
* `KnotContact.IsExpDecaying.comp_smooth`: decay of smooth functions of maps that decay.
-/

open Set Metric
open scoped ContDiff
open FloerAnalysis FloerAnalysis.Transverse HeegaardFloer ScaledHalfPlane

noncomputable section

namespace KnotContact

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {σ R : ℝ} {f : ℂ → F}

/-- A map that is exponentially small at an end of the strip and has bounded derivatives, as it
agrees there with a map `h` that has, decays exponentially with all derivatives. -/
theorem isExpDecaying_of_strip (hσ : σ = 1 ∨ σ = -1) {h : ℝ × ℝ → F}
    (hh : HasUniformDerivBounds ⊤ (fun _ : Unit => h) strip) {T : ℝ}
    (he : ∀ p ∈ strip, T ≤ σ * p.2 → f (endCoord p) = h p) {δ C : ℝ} (hδ : 0 < δ)
    (hf : ∀ w ∈ endStrip, R ≤ σ * w.re → ‖f w‖ ≤ C * Real.exp (-δ * (σ * w.re))) :
    IsExpDecaying σ f := by
  have hπ := Real.pi_pos
  obtain ⟨σ', hσ'⟩ : ∃ σ' : ℤˣ, ((σ' : ℤ) : ℝ) = σ := by
    rcases hσ with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hre : ∀ p : ℝ × ℝ, σ * (endCoord p).re = Real.pi * (σ * p.2) := fun p => by
    rw [endCoord_re]; ring
  have habs : ∀ p : ℝ × ℝ, 0 ≤ σ * p.2 → |p.2| = σ * p.2 := fun p h => by
    rw [← abs_of_nonneg h, abs_mul, hσ1, one_mul]
  intro n
  set S := max (max T 0) (R / Real.pi) with hS
  have hend : HasBoundedDerivs ((f ∘ endCoord) ∘ endMap σ') S :=
    hasBoundedDerivs_congr (hasBoundedDerivs_end hh σ' S) fun p hp => by
      refine he _ (endMap_mem_strip σ' (halfStrip_subset_strip S hp)) ?_
      rw [endMap_apply, hσ', ← mul_assoc, hσ2, one_mul]
      exact ((le_max_left _ _).trans (le_max_left _ _)).trans hp.2
  obtain ⟨ε, hε, C', N, h'⟩ := exists_decay_end σ' hend (mul_pos hδ hπ) (C := C) (fun p hp hT => by
    rw [hσ'] at hT
    rw [habs p (((le_max_right _ _).trans (le_max_left _ _)).trans hT)]
    refine (hf _ (endCoord_mem_iff.2 hp) ?_).trans_eq ?_
    · rw [hre, ← div_le_iff₀' hπ]
      exact (le_max_right _ _).trans hT
    · rw [hre]
      ring_nf) n
  refine ⟨ε / Real.pi, div_pos hε hπ, C' * ‖(endCoord.symm : ℂ →L[ℝ] ℝ × ℝ)‖ ^ n,
    Real.pi * max N 0, fun w hw hR => ?_⟩
  obtain ⟨p, rfl⟩ := endCoord.surjective w
  rw [hre] at hR ⊢
  have hR' := le_of_mul_le_mul_left hR hπ
  have h1 := h' p (endCoord_mem_iff.1 hw) (by rw [hσ']; exact (le_max_left _ _).trans hR')
  rw [habs p ((le_max_right _ _).trans hR')] at h1
  refine (norm_iteratedFDerivWithin_le_endCoord f n hw).trans ?_
  rw [endCoord.symm_apply_apply, show -(ε / Real.pi) * (Real.pi * (σ * p.2)) = -ε * (σ * p.2) by
    field_simp, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The height in the strip has bounded derivatives. -/
theorem hasUniformDerivBounds_height :
    HasUniformDerivBounds ⊤ (fun _ : Unit => fun p : ℝ × ℝ => Real.pi * p.1) strip := by
  set L : ℝ × ℝ →L[ℝ] ℝ := Real.pi • ContinuousLinearMap.fst ℝ ℝ ℝ
  exact (HasUniformDerivBounds.of_fderivWithin (f := fun _ : Unit => L) (n := ⊤)
    TR.uniqueDiffOn_strip (C := Real.pi) (fun _ p hp => by
      change |Real.pi * p.1| ≤ Real.pi
      rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hp.1.1)]
      exact mul_le_of_le_one_right Real.pi_pos.le hp.1.2)
    (fun _ => L.differentiable.differentiableOn)
    ((HasUniformDerivBounds.of_const (c := fun _ : Unit => L) fun _ => le_rfl).congr
      fun _ p hp => L.fderivWithin (TR.uniqueDiffOn_strip p hp))).of_le le_top

/-- A smooth function of the height in the strip and of a map that decays at an end decays there if
it vanishes where that map does. -/
theorem IsExpDecaying.comp_smooth [FiniteDimensional ℝ E] (hσ : σ = 1 ∨ σ = -1) {G : ℝ × E → F}
    (hG : ContDiff ℝ ∞ G) (h0 : ∀ t, G (t, 0) = 0) {g : ℂ → E} (hg : IsExpDecaying σ g)
    (hgs : ContDiffOn ℝ ∞ g {w ∈ endStrip | R ≤ σ * w.re}) :
    IsExpDecaying σ fun w => G (w.im, g w) := by
  have hπ := Real.pi_pos
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hre : ∀ p : ℝ × ℝ, σ * (endCoord p).re = Real.pi * (σ * p.2) := fun p => by
    rw [endCoord_re]; ring
  set T : ℝ := R / Real.pi
  -- the map that decays, cut off to the end
  have hu : HasUniformDerivBounds ⊤ (fun _ : Unit => fun p => endCutoff σ T p • (g ∘ endCoord) p)
      strip := hasUniformDerivBounds_cutoff hσ1 (hgs.comp endCoord.contDiff.contDiffOn fun p hp =>
      ⟨endCoord_mem_iff.2 hp.1, by rw [hre, ← div_le_iff₀' hπ]; exact hp.2⟩) fun n => by
    obtain ⟨δ, hδ, C, N, h⟩ := hg n
    refine ⟨|C| * ‖(endCoord : (ℝ × ℝ) →L[ℝ] ℂ)‖ ^ n, max (N / Real.pi) 0, fun p hp hN =>
      (norm_iteratedFDerivWithin_endCoord_le g n hp).trans (mul_le_mul_of_nonneg_right
        ((h _ (endCoord_mem_iff.2 hp) ?_).trans ?_) (by positivity))⟩
    · rw [hre, ← div_le_iff₀' hπ]
      exact (le_max_left _ _).trans hN
    · refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 ?_))
      rw [hre]
      nlinarith [mul_nonneg hδ.le (mul_nonneg hπ.le ((le_max_right _ _).trans hN))]
  obtain ⟨M, hM0, hM⟩ := hu.exists_norm_le
  set K := Icc (0 : ℝ) Real.pi ×ˢ closedBall (0 : E) (M + 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 _)
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hπ).prod (uniqueDiffOn_convex
    (convex_closedBall 0 _) ⟨0, ball_subset_interior_closedBall (mem_ball_self (by positivity))⟩)
  have hh := (HasUniformDerivBounds.of_contDiffOn_isCompact (ι := Unit) (n := ⊤)
    (hG.of_le le_rfl).contDiffOn uniqueDiffOn_univ hK (subset_univ _) Subset.rfl hKu).comp
      (hasUniformDerivBounds_height.prodMk hu TR.uniqueDiffOn_strip) hKu TR.uniqueDiffOn_strip
      fun _ p hp => ⟨endCoord_im p ▸ endCoord_mem_iff.2 hp,
        mem_closedBall_zero_iff.2 ((hM () p hp).trans (by linarith))⟩
  obtain ⟨C, hC⟩ := (hG.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact hK
  have hgu : ∀ p : ℝ × ℝ, T + 2 ≤ σ * p.2 → endCutoff σ T p • (g ∘ endCoord) p = g (endCoord p) :=
    fun p hp => (congrArg (· • _) (endCutoff_eq_one hp)).trans (one_smul _ _)
  obtain ⟨δ, hδ, C₀, N, h⟩ := hg 0
  refine isExpDecaying_of_strip hσ hh (T := T + 2) (fun p hp hT => ?_) hδ (C := C * C₀)
    (R := max (Real.pi * (T + 2)) N) fun w hw hR => ?_
  · rw [hgu p hT, endCoord_im]
  · obtain ⟨p, rfl⟩ := endCoord.surjective w
    have hp := endCoord_mem_iff.1 hw
    have h1 := hgu p (le_of_mul_le_mul_left ((le_max_left _ _).trans (hR.trans_eq (hre p))) hπ)
    have h2 := hM () p hp
    rw [h1] at h2
    have h3 := hC.dist_le_mul (endCoord p |>.im, g (endCoord p))
      ⟨hw, mem_closedBall_zero_iff.2 (h2.trans (by linarith))⟩ ((endCoord p).im, 0)
      ⟨hw, mem_closedBall_self (by positivity)⟩
    have h4 := h _ hw ((le_max_right _ _).trans hR)
    rw [norm_iteratedFDerivWithin_zero] at h4
    rw [h0, dist_zero_right, dist_prod_same_left, dist_zero_right] at h3
    exact h3.trans ((mul_le_mul_of_nonneg_left h4 C.coe_nonneg).trans_eq (mul_assoc _ _ _).symm)

end KnotContact
