/-
Smooth frames along a smooth curve of nonzero vectors.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Links3.Analysis.LinearEquation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Frames along a curve of vectors

A smooth curve `d` of vectors that do not vanish on `[-1, 1]` is there the image of one vector under
a smooth family of invertible linear maps: these solve the linear differential equation of which
`d` is a solution.

## Main results

* `HandleCalculus.Gompf.exists_eq_smul`: a smooth curve is divisible by its zeros.
* `HandleCalculus.Gompf.exists_frame`: the family of linear maps.
-/

open Set Metric Function
open scoped ContDiff

namespace HandleCalculus.Gompf

variable {G : Type*} [NormedAddCommGroup G]

/-- A smooth curve is divisible by its zeros. -/
theorem exists_eq_smul [NormedSpace ℝ G] [CompleteSpace G] {p : ℝ → G} (hp : ContDiff ℝ ∞ p)
    {a : ℝ} (ha : p a = 0) : ∃ q : ℝ → G, ContDiff ℝ ∞ q ∧ ∀ u, p u = (u - a) • q u := by
  have hp' : ContDiff ℝ ∞ fun u => p (u + a) := hp.comp (contDiff_id.add contDiff_const)
  refine ⟨fun u => Hadamard.meanFDeriv (fun u => p (u + a)) (u - a) 1,
    ((Hadamard.contDiff_meanFDeriv hp').comp (contDiff_id.sub contDiff_const)).clm_apply
      contDiff_const, fun u => ?_⟩
  have h := Hadamard.meanFDeriv_apply hp' (u - a)
  rw [sub_add_cancel, zero_add, ha, sub_zero] at h
  rw [← h, ← map_smul, smul_eq_mul, mul_one]

/-- A solution of a linear differential equation with smooth coefficient is smooth. -/
theorem contDiff_of_hasDerivAt_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {κ F : ℝ → A}
    (hκ : ContDiff ℝ ∞ κ) (hF : ∀ s, HasDerivAt F (κ s * F s) s) : ContDiff ℝ ∞ F := by
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => (hF s).continuousAt)
  | succ n ih =>
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun s => (hF s).differentiableAt, by simp, ?_⟩
    rw [funext fun s => (hF s).deriv]
    exact (hκ.of_le (by exact_mod_cast le_top)).mul ih

/-- A solution of a linear differential equation that begins with `1` is invertible. -/
theorem injective_of_hasDerivAt_mul [NormedSpace ℝ G] {κ F : ℝ → G →L[ℝ] G} (hκ : Continuous κ)
    (h0 : F 0 = 1) (hF : ∀ s, HasDerivAt F (κ s * F s) s) (τ : ℝ) : Injective (F τ) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h := Published3.LinearEquation.eqOn (τ := τ) (L := fun s => -κ (τ - s))
    (f := fun s => F (τ - s) w) (g := fun _ => 0)
    (hκ.comp (continuous_const.sub continuous_id)).neg.continuousOn (fun t _ => ?_)
    (fun t _ => by simpa using hasDerivWithinAt_const t (uIcc 0 τ) (0 : G)) (by simpa using hw)
    right_mem_uIcc
  · simpa [h0] using h
  · have h1 : HasDerivAt (fun s => F s w) ((κ (τ - t) * F (τ - t)) w) (τ - t) :=
      (hF (τ - t)).clm_apply (hasDerivAt_const _ w) |>.congr_deriv (by simp)
    refine (h1.scomp t ((hasDerivAt_id t).const_sub τ)).hasDerivWithinAt.congr_deriv ?_
    simp

variable [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- A smooth curve of vectors that do not vanish on `[-1, 1]` is there the image of one vector under
a smooth family of invertible linear maps. -/
theorem exists_frame {d : ℝ → G} (hd : ContDiff ℝ ∞ d) (h0 : ∀ u ∈ Icc (-1 : ℝ) 1, d u ≠ 0) :
    ∃ g : ℝ → G ≃L[ℝ] G, ContDiff ℝ ∞ (fun u => (g u : G →L[ℝ] G)) ∧
      ∃ δ > 0, ∀ u, |u| < 1 + δ → g u (d 0) = d u := by
  have : CompleteSpace G := FiniteDimensional.complete ℝ G
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ > 0, cthickening δ (closedBall (0 : ℝ) 1) ⊆ {u | d u ≠ 0} :=
    (isCompact_closedBall 0 1).exists_cthickening_subset_open
      (isOpen_ne_fun hd.continuous continuous_const) fun u hu => h0 u (by
        rwa [Real.closedBall_eq_Icc, zero_sub, zero_add] at hu)
  rw [cthickening_closedBall hδ.le zero_le_one] at hδd
  let ζ : ContDiffBump (0 : ℝ) := ⟨1 + δ / 2, δ + 1, by positivity, by linarith⟩
  let κ : ℝ → G →L[ℝ] G := fun u => (ζ u * (‖d u‖ ^ 2)⁻¹) • (innerSL ℝ (d u)).smulRight (deriv d u)
  have hκ : ContDiff ℝ ∞ κ := contDiff_iff_contDiffAt.2 fun u => by
    by_cases hu : d u = 0
    · have hu' : u ∉ closedBall (0 : ℝ) (δ + 1) := fun h => hδd h hu
      refine (contDiffAt_const (c := (0 : G →L[ℝ] G))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hu'] with x hx
      have : ζ x = 0 := ζ.zero_of_le_dist (le_of_lt (not_le.1 hx))
      simp [κ, this]
    · have hd' : ContDiff ℝ ∞ (deriv d) := (contDiff_infty_iff_deriv.1 hd).2
      exact (ζ.contDiff.contDiffAt.mul ((hd.norm_sq ℝ).contDiffAt.inv (by simpa using hu))).smul
        (((innerSL ℝ).contDiff.comp hd).smulRight hd').contDiffAt
  obtain ⟨F, hF0, hF⟩ := LinearEquationLine.exists_solution hκ.continuous
  have hinj := injective_of_hasDerivAt_mul hκ.continuous hF0 hF
  refine ⟨fun u => (LinearEquiv.ofInjectiveEndo (F u : G →ₗ[ℝ] G)
    (hinj u)).toContinuousLinearEquiv, contDiff_of_hasDerivAt_mul hκ hF, δ / 2, by positivity,
    fun u hu => ?_⟩
  refine Published3.LinearEquation.eqOn (τ := u) (L := κ) (f := fun s => F s (d 0)) (g := d)
    hκ.continuous.continuousOn (fun t _ => ?_) (fun t ht => ?_) (by simp [hF0]) right_mem_uIcc
  · exact ((hF t).clm_apply (hasDerivAt_const _ (d 0))).hasDerivWithinAt.congr_deriv (by simp)
  · have ht' : |t| ≤ |u| := by simpa using abs_sub_left_of_mem_uIcc ht
    have h1 : ζ t = 1 := ζ.one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, sub_zero]
      exact ht'.trans hu.le)
    have h2 : d t ≠ 0 := hδd (by
      rw [mem_closedBall, Real.dist_eq, sub_zero]
      linarith)
    refine ((hd.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt.congr_deriv ?_
    simp [κ, h1, h2]

end HandleCalculus.Gompf
