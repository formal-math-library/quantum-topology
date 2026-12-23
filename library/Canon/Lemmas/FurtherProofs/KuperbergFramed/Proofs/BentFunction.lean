/-
The function of a bent surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ChartFunction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendZeros
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentSurface

/-!
# The function of a bent surface

A surface which is flat in a large ball of a chart can be bent there: the bend is again the zero set
of a function on the manifold without critical points on it.

## Main results

* `exists_isBentSurface`: the bend of a surface.
-/

open Set Filter Metric
open Canon.BirthModel (Space flat height cutoff)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The cut-off of the ball in which a surface is bent. -/
def bendBump : ContDiffBump (0 : Space) := ⟨50, 60, by norm_num, by norm_num⟩

theorem bendBump_eq_zero {y : Space} (hy : y ∉ closedBall (0 : Space) 60) : bendBump y = 0 :=
  bendBump.zero_of_le_dist (not_le.1 hy).le

theorem bendBump_eq_one {y : Space} (hy : ‖y‖ ≤ 50) : bendBump y = 1 :=
  bendBump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)

/-- Far from the origin nothing is bent. -/
theorem cutoff_eq_zero_of_le_norm {y : Space} (hy : 46 ≤ ‖y‖) : cutoff y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- The two models agree there. -/
theorem height_eq_flat {y : Space} (hy : 46 ≤ ‖y‖) : height 1 (-1) 0 y = flat 1 (-1) y := by
  rw [height, flat, Canon.BirthModel.coeff, cutoff_eq_zero_of_le_norm hy]
  ring

/-- The model of a bend is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ (height 1 (-1) 0) := by
  have h := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hc : ContDiff ℝ ∞ cutoff := h.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
  unfold height Canon.BirthModel.coeff
  fun_prop

/-- The zeros of the model of a bend are regular. -/
theorem fderiv_height_ne_zero {y : Space} (hy : ‖y‖ ≤ 60) (h0 : height 1 (-1) 0 y = 0) :
    fderiv ℝ (height 1 (-1) 0) y ≠ 0 := fun h => by
  have hv : ∀ i, fderiv ℝ (height 1 (-1) 0) y (EuclideanSpace.single i 1) = 0 := fun i => by
    rw [h]
    rfl
  have h1 := hv 0
  have h2 := hv 1
  have h3 := hv 2
  rw [fderiv_height] at h1 h2 h3
  rw [height, Canon.BirthModel.coeff] at h0
  simp [EuclideanSpace.inner_single_right] at h0 h1 h2 h3
  have hN : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hc : ‖y‖ ^ 2 ≤ 1024 → cutoff y = 1 := fun h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hN' : ‖y‖ ^ 2 ≤ 3600 := by nlinarith [norm_nonneg y]
  have hD : 0 ≤ deriv Real.smoothTransition (2 - ‖y‖ ^ 2 / 1024) ∧
      deriv Real.smoothTransition (2 - ‖y‖ ^ 2 / 1024) ≤ 2 :=
    ⟨Real.smoothTransition.monotone.deriv_nonneg, Canon.deriv_smoothTransition_le_two _⟩
  generalize deriv Real.smoothTransition (2 - ‖y‖ ^ 2 / 1024) = D at *
  generalize y 0 = x at *
  generalize y 1 = v at *
  generalize y 2 = w at *
  generalize cutoff y = c at *
  have hx : |x| ≤ 60 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg v, sq_nonneg w]) (by norm_num)
  have hx' := abs_le.1 hx
  have he : -1 < x * (D / 256) ∧ x * (D / 256) < 1 := by constructor <;> nlinarith
  have hv : v = 0 := by
    have : v * (2 + x * (D / 256)) = 0 := by linear_combination h2
    exact (mul_eq_zero.1 this).resolve_right (by linarith [he.1])
  have hw : w = 0 := by
    have : w * (x * (D / 256) - 2) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 this).resolve_right (by linarith [he.2])
  subst hv hw
  have hx0 : x = 0 := by
    have : x ^ 3 * (2 / 3 + D / 256) = 0 := by linear_combination x * h1 - h0
    exact (pow_eq_zero_iff (by norm_num)).1 ((mul_eq_zero.1 this).resolve_right
      (by linarith [hD.1]))
  subst hx0
  rw [hc (by rw [hN]; norm_num)] at h1
  norm_num at h1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ}
  {ψ : OpenPartialHomeomorph M Space} {u : Space → ℝ}

/-- The function `h`, replaced by a function `u` of the chart in the ball in which a surface is
bent. -/
def bendMix (ψ : OpenPartialHomeomorph M Space) (u : Space → ℝ) (h : M → ℝ) : M → ℝ :=
  chartMix ψ bendBump u h

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The new function far from the centre of the chart. -/
theorem bendMix_of_notMem {p : M} (hp : p ∉ ψ.symm '' closedBall 0 60) : bendMix ψ u h p = h p :=
  chartMix_of_notMem (fun _ => bendBump_eq_zero) hp

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The signs of the new function in the chart. -/
theorem sign_bendMix (hball : closedBall 0 128 ⊆ ψ.target)
    (hs : ∀ y ∈ closedBall (0 : Space) 128,
      SignType.sign (h (ψ.symm y)) = SignType.sign (flat 1 (-1) y))
    (hu : ∀ y, 47 ≤ ‖y‖ → u y = flat 1 (-1) y) {y : Space} (hy : ‖y‖ ≤ 128) :
    SignType.sign (bendMix ψ u h (ψ.symm y)) = SignType.sign (u y) := by
  have hy' := mem_closedBall_zero_iff.2 hy
  refine sign_chartMix (hball hy') bendBump.nonneg bendBump.le_one ?_
  rcases le_or_gt ‖y‖ 50 with h1 | h1
  · exact .inl (bendBump_eq_one h1)
  · exact .inr (by rw [hs y hy', hu y (by linarith)])

/-- The new function is smooth. -/
theorem contMDiff_bendMix [T2Space M] (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hball : closedBall 0 128 ⊆ ψ.target) (hu : ContDiff ℝ ∞ u)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (bendMix ψ u h) :=
  contMDiff_chartMix hψ (isCompact_closedBall (0 : Space) 60)
    ((closedBall_subset_closedBall (by norm_num)).trans hball) bendBump.contDiff
    (fun _ => bendBump_eq_zero) hu hh

variable [IsManifold (𝓡 3) ∞ M]

/-- The zeros of the new function are regular. -/
theorem mfderiv_bendMix_ne_zero [T2Space M] (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hball : closedBall 0 128 ⊆ ψ.target)
    (hs : ∀ y ∈ closedBall (0 : Space) 128,
      SignType.sign (h (ψ.symm y)) = SignType.sign (flat 1 (-1) y))
    (hu : ContDiff ℝ ∞ u) (hu' : ∀ y, 47 ≤ ‖y‖ → u y = flat 1 (-1) y)
    (hureg : ∀ y, ‖y‖ ≤ 60 → u y = 0 → fderiv ℝ u y ≠ 0) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) {p : M} (hp : bendMix ψ u h p = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (bendMix ψ u h) p ≠ 0 := by
  refine mfderiv_chartMix_ne_zero hψ (isCompact_closedBall (0 : Space) 60)
    ((closedBall_subset_closedBall (by norm_num)).trans hball) bendBump.contDiff
    (fun _ => bendBump_eq_zero) (fun y => ⟨bendBump.nonneg, bendBump.le_one⟩) hu hh
    (fun y hy => hureg y (mem_closedBall_zero_iff.1 hy)) hreg (fun y hy => ?_) hp
  have hn := (continuous_norm (E := Space)).continuousAt (x := y)
  have hy' := mem_closedBall_zero_iff.1 hy
  rcases lt_or_ge ‖y‖ 50 with h1 | h1
  · exact .inl ((hn.eventually (gt_mem_nhds h1)).mono fun z hz => bendBump_eq_one hz.le)
  · refine .inr ?_
    filter_upwards [hn.eventually (lt_mem_nhds (show 47 < ‖y‖ by linarith)),
      hn.eventually (gt_mem_nhds (show ‖y‖ < 128 by linarith))] with z hz hz'
    rw [hs z (mem_closedBall_zero_iff.2 hz'.le), hu' z hz.le]

/-- **A flat surface can be bent** in a large ball of a chart. -/
theorem exists_isBentSurface [T2Space M] (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hball : closedBall 0 128 ⊆ ψ.target)
    (hs : ∀ y ∈ closedBall (0 : Space) 128,
      SignType.sign (h (ψ.symm y)) = SignType.sign (flat 1 (-1) y)) :
    ∃ h', IsBentSurface h h' ψ := by
  have hu : ∀ y : Space, 47 ≤ ‖y‖ → height 1 (-1) 0 y = flat 1 (-1) y := fun y hy =>
    height_eq_flat (by linarith)
  refine ⟨bendMix ψ (height 1 (-1) 0) h, hh, hreg, contMDiff_bendMix hψ hball contDiff_height hh,
    fun p => mfderiv_bendMix_ne_zero hψ hball hs contDiff_height hu
      (fun y => fderiv_height_ne_zero) hh hreg, hψ, hball, hs,
    fun y hy => sign_bendMix hball hs hu (mem_closedBall_zero_iff.1 hy), fun p hp => ?_⟩
  rw [bendMix_of_notMem fun h1 => hp (image_mono (closedBall_subset_closedBall (by norm_num)) h1)]

end FurtherProofs.KuperbergFramed

end
