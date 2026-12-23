/-
Data for turning a normal field of a disc into the constant one.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.ContinuousLog.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Normal fields of a disc

A smooth field on a closed disc with values in `ℂ × ℂ`, never horizontal and equal to `(0, I)` on
the circle, extends to a larger open disc together with a field that is `(0, I)` on the closed
disc, has the same values near the outer edge and differs in the vertical part by the exponential
of a smooth function vanishing there and on the circle: the disc is simply connected.

## Main results

* `Lasagna.contDiffAt_of_exp_eq`: a continuous logarithm of a smooth function is smooth.
* `Lasagna.exists_framingPath`
-/

open scoped ContDiff Topology Manifold
open Metric Set Function Filter Module

noncomputable section

namespace Lasagna

/-- A continuous logarithm of a smooth function is smooth. -/
theorem contDiffAt_of_exp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g f : E → ℂ}
    {x : E} (hg : ContinuousAt g x) (hf : ContDiffAt ℝ ∞ f x)
    (he : ∀ᶠ y in 𝓝 x, Complex.exp (g y) = f y) : ContDiffAt ℝ ∞ g x := by
  have hx : Complex.exp (g x) = f x := he.self_of_nhds
  have h0 : f x ≠ 0 := hx ▸ Complex.exp_ne_zero _
  have hlog : ContDiffAt ℝ ∞ (fun y => g x + Complex.log (f y / f x)) x :=
    contDiffAt_const.add (ContDiffAt.comp x (g := Complex.log)
      ((Complex.contDiffAt_log (by simp [h0])).restrict_scalars ℝ)
      (hf.div_const _))
  refine hlog.congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ y in 𝓝 x, |(g y - g x).im| < Real.pi :=
    (Complex.continuous_im.continuousAt.comp (hg.sub continuousAt_const)).abs.eventually_lt
      continuousAt_const (by simp [Real.pi_pos])
  filter_upwards [he, hnear] with y hy hy'
  rw [abs_lt] at hy'
  rw [← hy, ← hx, ← Complex.exp_sub, Complex.log_exp hy'.1 hy'.2.le, add_sub_cancel]

/-- A continuous function on a circle whose exponential is constant there is constant there. -/
theorem eq_of_exp_eq_on_sphere {g : ℂ → ℂ} {R : ℝ} {c : ℂ} (hg : ContinuousOn g (sphere 0 R))
    (he : ∀ w ∈ sphere (0 : ℂ) R, Complex.exp (g w) = c) {w w' : ℂ} (hw : w ∈ sphere (0 : ℂ) R)
    (hw' : w' ∈ sphere (0 : ℂ) R) : g w = g w' := by
  have hS : IsPreconnected (sphere (0 : ℂ) R) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 R
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((he w hw).trans (he w' hw').symm)
  by_contra hne
  have hn0 : n ≠ 0 := fun h => hne (by simpa [h] using hn)
  let φ : ℂ → ℝ := fun u => (g u - g w').im / (2 * Real.pi)
  have hφ : ContinuousOn φ (sphere (0 : ℂ) R) :=
    (Complex.continuous_im.comp_continuousOn (hg.sub continuousOn_const)).div_const _
  have hφint : ∀ u ∈ sphere (0 : ℂ) R, ∃ j : ℤ, φ u = j := fun u hu => by
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((he u hu).trans (he w' hw').symm)
    refine ⟨j, ?_⟩
    show (g u - g w').im / (2 * Real.pi) = j
    rw [hj, add_sub_cancel_left, div_eq_iff (by positivity)]
    simp
  have hw0 : φ w' = 0 := by simp [φ]
  have hwn : φ w = n := by
    show (g w - g w').im / (2 * Real.pi) = n
    rw [hn, add_sub_cancel_left, div_eq_iff (by positivity)]
    simp
  have hmem : ((if 0 < n then (1 / 2 : ℝ) else -(1 / 2))) ∈ uIcc (φ w') (φ w) := by
    rw [hw0, hwn]
    split_ifs with h
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      exact mem_uIcc.2 (Or.inl ⟨by norm_num, by linarith⟩)
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      exact mem_uIcc.2 (Or.inr ⟨by linarith, by norm_num⟩)
  obtain ⟨u, hu, hu'⟩ := (hS.image φ hφ).ordConnected.uIcc_subset
    (mem_image_of_mem φ hw') (mem_image_of_mem φ hw) hmem
  obtain ⟨j, hj⟩ := hφint u hu
  rw [hu'] at hj
  split_ifs at hj with h
  · have : ((2 * j : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective this
    omega
  · have : ((2 * j : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective this
    omega

/-- **The fields of a framing path.** -/
theorem exists_framingPath {R B : ℝ} (hR : 0 < R) (hB : R < B) {n : ℂ → ℂ × ℂ}
    (hn : ContDiffOn ℝ ∞ n (closedBall 0 R)) (hne : ∀ w ∈ closedBall (0 : ℂ) R, (n w).2 ≠ 0)
    (hbd : ∀ w ∈ sphere (0 : ℂ) R, n w = (0, Complex.I)) :
    ∃ (R' : ℝ) (ν ν' : ℂ → ℂ × ℂ) (ℓ : ℂ → ℂ) (C : Set ℂ), R < R' ∧ R' ≤ B ∧
      ContDiffOn ℝ ∞ ν (ball 0 R') ∧ ContDiffOn ℝ ∞ ν' (ball 0 R') ∧
      ContDiffOn ℝ ∞ ℓ (ball 0 R') ∧ IsCompact C ∧ C ⊆ ball 0 R' ∧ closedBall 0 R ⊆ C ∧
      (∀ w ∈ ball (0 : ℂ) R', (ν w).2 ≠ 0 ∧ (ν' w).2 = Complex.exp (ℓ w) * (ν w).2) ∧
      (∀ w ∈ ball (0 : ℂ) R' \ C, ν' w = ν w ∧ ℓ w = 0) ∧
      (∀ w ∈ sphere (0 : ℂ) R, ν' w = ν w ∧ ℓ w = 0) ∧
      ∀ w ∈ closedBall (0 : ℂ) R, ν w = n w ∧ ν' w = (0, Complex.I) := by
  -- an extension
  let ρ : ℂ → ℝ := fun y => R ^ 2 - ‖y‖ ^ 2
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hρ0 : ∀ y, 0 ≤ ρ y ↔ y ∈ closedBall (0 : ℂ) R := fun y => by
    rw [mem_closedBall_zero_iff, sub_nonneg, sq_le_sq₀ (norm_nonneg _) hR.le]
  have hρd : ∀ y : ℂ, fderiv ℝ ρ y y = -(2 * ‖y‖ ^ 2) := fun y => by
    have h : HasFDerivAt ρ (-(2 • innerSL ℝ y)) y :=
      ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_sub (R ^ 2)
    rw [h.fderiv, neg_apply, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      two_nsmul, two_mul]
  obtain ⟨ν₀, hν₀, hν₀n⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓘(ℝ, ℂ))
    (isClosed_closedBall (x := (0 : ℂ)) (ε := R)) (f := n) fun x hx => by
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | heq
    · exact ⟨ball 0 R, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt), n,
        (hn.mono ball_subset_closedBall).contMDiffOn, fun _ _ => rfl⟩
    · obtain ⟨e, O, hO, hxO, he, heq'⟩ := SeeleyExtension.exists_contDiffOn_extension_of_regular
        (ρ := ρ) isOpen_univ (mem_univ x) hρ.contDiffOn (v := x)
        (by rw [hρd, heq]; nlinarith) (f := n) univ_mem
        (hn.mono fun y hy => (hρ0 y).1 hy.2)
      exact ⟨O, hO.mem_nhds hxO, e, he.contMDiffOn, fun y hy => heq' y hy.1 ((hρ0 y).2 hy.2)⟩
  have hν₀' : ContDiff ℝ ∞ ν₀ := contMDiff_iff_contDiff.1 hν₀
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : ℂ) R).exists_cthickening_subset_open
    (isOpen_ne_fun (continuous_snd.comp hν₀'.continuous) continuous_const)
    (fun w hw => show (ν₀ w).2 ≠ 0 by rw [hν₀n hw]; exact hne w hw)
  rw [cthickening_closedBall hδ.le hR.le] at hδU
  set R' := min B (R + δ)
  have hRR' : R < R' := lt_min hB (lt_add_of_pos_right R hδ)
  have hU : ∀ w ∈ closedBall (0 : ℂ) R', (ν₀ w).2 ≠ 0 := fun w hw =>
    hδU (closedBall_subset_closedBall ((min_le_right _ _).trans_eq (add_comm _ _)) hw)
  -- the logarithm
  let f : ℂ → ℂ := fun w => Complex.I / (ν₀ w).2
  have hfc : ContinuousOn f (closedBall 0 R') :=
    continuousOn_const.div (continuous_snd.comp hν₀'.continuous).continuousOn hU
  obtain ⟨g, hg, hge⟩ := ContinuousLog.hasLogOn_of_isCompact_convex (isCompact_closedBall _ _)
    (convex_closedBall _ _) hfc fun w hw => div_ne_zero Complex.I_ne_zero (hU w hw)
  have hsph : sphere (0 : ℂ) R ⊆ closedBall 0 R' :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall hRR'.le)
  have hgc : ∀ w ∈ sphere (0 : ℂ) R, Complex.exp (g w) = 1 := fun w hw => by
    rw [← hge w (hsph hw)]
    show Complex.I / (ν₀ w).2 = 1
    rw [hν₀n (sphere_subset_closedBall hw), hbd w hw, div_self Complex.I_ne_zero]
  have hR0 : (R : ℂ) ∈ sphere (0 : ℂ) R := by simp [abs_of_pos hR]
  let l : ℂ → ℂ := fun w => g w - g R
  have hle : ∀ w ∈ closedBall (0 : ℂ) R', Complex.exp (l w) * (ν₀ w).2 = Complex.I := fun w hw => by
    show Complex.exp (g w - g R) * _ = _
    rw [Complex.exp_sub, hgc _ hR0, div_one, ← hge w hw]
    exact div_mul_cancel₀ _ (hU w hw)
  have hl : ContDiffOn ℝ ∞ l (ball 0 R') := fun w hw => by
    refine ((contDiffAt_of_exp_eq (hg.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hw)
      ball_subset_closedBall)) ?_ (eventually_of_mem (isOpen_ball.mem_nhds hw) fun y hy =>
        (hge y (ball_subset_closedBall hy)).symm)).sub contDiffAt_const).contDiffWithinAt
    exact contDiffAt_const.mul ((contDiff_snd.comp hν₀').contDiffAt.inv
      (hU w (ball_subset_closedBall hw)))
  -- the cut-off
  let χ : ContDiffBump (0 : ℂ) := ⟨R, (R + R') / 2, hR, by linarith⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  refine ⟨R', ν₀, fun w => ((1 - χ w) • (ν₀ w).1, Complex.exp ((χ w : ℂ) * l w) * (ν₀ w).2),
    fun w => (χ w : ℂ) * l w, closedBall 0 ((R + R') / 2), hRR', min_le_left _ _,
    hν₀'.contDiffOn, ?_, (Complex.ofRealCLM.contDiff.comp hχ).contDiffOn.mul hl,
    isCompact_closedBall _ _, closedBall_subset_ball (by linarith),
    closedBall_subset_closedBall (by linarith),
    fun w hw => ⟨hU w (ball_subset_closedBall hw), rfl⟩, fun w hw => ?_, fun w hw => ?_,
    fun w hw => ?_⟩
  · exact ((contDiff_const.sub hχ).smul (contDiff_fst.comp hν₀')).contDiffOn.prodMk
      ((((Complex.ofRealCLM.contDiff.comp hχ).contDiffOn.mul hl).cexp).mul
        (contDiff_snd.comp hν₀').contDiffOn)
  · have : χ w = 0 := χ.zero_of_le_dist (le_of_lt (by
      simpa only [mem_closedBall, not_le] using hw.2))
    simp [this]
  · have h1 : χ w = 1 := χ.one_of_mem_closedBall (sphere_subset_closedBall hw)
    have hlw : l w = 0 := sub_eq_zero.2 (eq_of_exp_eq_on_sphere
      (hg.mono hsph) hgc hw hR0)
    simp [h1, hlw, hν₀n (sphere_subset_closedBall hw), hbd w hw]
  · have h1 : χ w = 1 := χ.one_of_mem_closedBall hw
    refine ⟨hν₀n hw, ?_⟩
    simp [h1, hle w (closedBall_subset_closedBall hRR'.le hw)]

end Lasagna

end
