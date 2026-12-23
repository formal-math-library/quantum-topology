/-
The circle reparametrised to draw the line into a window.
-/
import Canon.Lemmas.Analysis.PeriodizeWindow
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Window
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Periodic

/-!
# A parameter of the circle for a window

A smooth increasing map of the line which commutes with the period and draws a multiple of the
parameter into a small window.

## Main results

* `HandleCalculus.Calculus.exists_windowParam`.
-/

noncomputable section

open Set Function Real
open scoped ContDiff Topology

namespace HandleCalculus.Calculus

/-- The drawing is short of its argument. -/
theorem mul_squashReal_mem {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 16)) (s : ℝ) :
    0 ≤ s * (s - c * squashReal (16 * s)) := by
  have hq : (1 : ℝ) ≤ √(1 + (16 * s) ^ 2) :=
    Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (16 * s)])
  have hi : (√(1 + (16 * s) ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have h16 : c * 16 * (√(1 + (16 * s) ^ 2))⁻¹ ≤ 1 :=
    mul_le_one₀ (by linarith [hc.2]) (by positivity) hi
  rw [show s * (s - c * squashReal (16 * s)) =
    s ^ 2 * (1 - c * 16 * (√(1 + (16 * s) ^ 2))⁻¹) by rw [squashReal, div_eq_mul_inv]; ring]
  exact mul_nonneg (sq_nonneg s) (by linarith)

/-- **A parameter for a window.** -/
theorem exists_windowParam {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 16)) (a : ℝ) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ (∀ s, P (s + 2 * π) = P s + 2 * π) ∧
      (∀ s, 0 < deriv P s) ∧ ∀ s, |s| ≤ 1 → P s = a + c * squashReal (16 * s) := by
  set q : ℝ → ℝ := fun s => (c * squashReal (16 * s) - s) * Cerf.bump s
  have hsq : ContDiff ℝ ∞ fun s => squashReal (16 * s) :=
    contDiff_squashReal.comp (contDiff_const.mul contDiff_id)
  have hq : ContDiff ℝ ∞ q :=
    ((contDiff_const.mul hsq).sub contDiff_id).mul Cerf.contDiff_bump
  have hq0 : ∀ s, 3 / 2 ≤ |s| → q s = 0 := fun s hs => by simp [q, Cerf.bump_eq_zero hs]
  obtain ⟨B, hB, hper, hBeq⟩ := Analysis.exists_periodic_eq_window (B₀ := fun _ => q)
    (hq.comp contDiff_snd) (s₀ := 0) (r := 3 / 2) (by linarith [pi_gt_three])
    fun _ s hs => hq0 s (by simpa using hs)
  have hBs : ContDiff ℝ ∞ (B 0) := hB.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  have hBq : ∀ s ∈ Icc (-π) π, B 0 s = q s := fun s hs =>
    hBeq 0 s (by simpa [abs_le] using And.intro hs.1 hs.2)
  refine ⟨fun s => a + s + B 0 s,
    (contDiff_const.add contDiff_id).add hBs, fun s => ?_, fun s => ?_, fun s hs => ?_⟩
  · have := hper 0 s
    linarith
  · have hd : HasDerivAt (fun s => a + s + B 0 s) (1 + deriv (B 0) s) s :=
      ((hasDerivAt_id s).const_add a).add (hBs.differentiable (by simp) s).hasDerivAt
    rw [hd.deriv]
    obtain ⟨t, z, ht, rfl⟩ := Cerf.exists_eq_add_int s
    have e1 : deriv (B 0) (t + z * (2 * π)) = deriv (B 0) t := by
      rw [← deriv_comp_add_const]
      congr 1
      funext x
      exact (hper 0).int_mul z x
    have hu : UniqueDiffWithinAt ℝ (Icc (-π) π) t :=
      uniqueDiffOn_Icc (by linarith [pi_pos]) t (Ioc_subset_Icc_self ht)
    have hd' := ((hBs.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s := Icc (-π) π))
      |>.congr (fun x hx => (hBq x hx).symm) (hBq t (Ioc_subset_Icc_self ht)).symm
    rw [e1, hu.eq_deriv _ hd' (hq.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt]
    obtain ⟨b, hb, hdb⟩ : ∃ b : ℝ, 0 ≤ b ∧ HasDerivAt (fun x => squashReal (16 * x)) b t :=
      ⟨_, (strictMono_squashReal.monotone.comp
          fun x y hxy => mul_le_mul_of_nonneg_left hxy (by norm_num)).deriv_nonneg,
        (hsq.differentiable (by simp) t).hasDerivAt⟩
    have hqd : HasDerivAt q ((c * b - 1) * Cerf.bump t +
        (c * squashReal (16 * t) - t) * deriv Cerf.bump t) t :=
      ((hdb.const_mul c).sub (hasDerivAt_id t)).mul
        (Cerf.contDiff_bump.differentiable (by simp) t).hasDerivAt
    rw [hqd.deriv]
    have h1 := Cerf.bump_mem_Icc t
    have h3 : 0 ≤ (c * squashReal (16 * t) - t) * deriv Cerf.bump t := by
      rcases eq_or_ne t 0 with rfl | hne
      · simp [squashReal]
      refine nonneg_of_mul_nonneg_right ?_ (sq_pos_of_ne_zero hne)
      have h5 := mul_nonneg (mul_squashReal_mem hc t)
        (neg_nonneg.2 (Cerf.mul_deriv_bump_nonpos t))
      linear_combination h5
    rcases eq_or_lt_of_le h1.2 with h4 | h4
    · have hb0 : 0 < b := by
        refine lt_of_le_of_ne hb fun h0 => ?_
        have hd2 := ((contDiffAt_unsquashReal (abs_squashReal_lt_one (16 * t))).differentiableAt
          (by simp)).hasDerivAt.comp t hdb
        rw [← h0, mul_zero] at hd2
        have hd3 : HasDerivAt (fun x : ℝ => 16 * x) 16 t := by
          simpa using (hasDerivAt_id t).const_mul 16
        have h5 := hd3.unique (hd2.congr_of_eventuallyEq
          (.of_forall fun x => (unsquashReal_squashReal _).symm))
        norm_num at h5
      rw [h4] at *
      nlinarith [mul_pos hc.1 hb0]
    · nlinarith [mul_nonneg (mul_nonneg hc.1.le hb) h1.1]
  · simp only [hBq s ⟨by linarith [(abs_le.1 hs).1, pi_gt_three],
      by linarith [(abs_le.1 hs).2, pi_gt_three]⟩, q, Cerf.bump_eq_one hs]
    ring

end HandleCalculus.Calculus

end
