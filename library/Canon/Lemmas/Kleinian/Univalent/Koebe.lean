/-
A quarter theorem of Koebe's kind, with a constant that is not the best one.
-/
import Canon.Lemmas.Kleinian.Uniformisation.JordanDomain
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The distance to the boundary of a univalent image

If a holomorphic injection `f` of the unit disc omits `w`, a logarithm of `(w - f) / (w - f 0)`
takes no two values that differ by a non-zero period of the exponential, so its image holds no disc
of radius more than `π`.  By Bloch's theorem this bounds its derivative at `0`, that is
`‖f' 0‖ / ‖w - f 0‖`.  In the other direction the Schwarz lemma for the inverse applies.  So the
distance from `f 0` to the complement of the image is comparable with `‖f' 0‖`.

## Main results

* `Kleinian.Univalent.exists_ball_subset_image`: Bloch's theorem with a rough constant.
* `Kleinian.Univalent.norm_deriv_le_mul_norm_sub`: an omitted value is not near the centre.
* `Kleinian.Univalent.ball_subset_image`: a disc of radius proportional to the derivative lies in
  the image.
* `Kleinian.Univalent.le_mul_norm_deriv`: a disc in the image has at most that radius.
* `Kleinian.Univalent.mul_norm_le_norm_sub`: the lower growth estimate.
-/

open Complex Metric Set Filter Topology Function
open scoped Real

namespace Kleinian.Univalent

variable {f : ℂ → ℂ} {a w : ℂ} {d R : ℝ}

/-- Bloch's theorem with a rough constant: the image of the unit disc under a holomorphic map
contains a disc whose radius is proportional to the derivative at the centre. -/
theorem exists_ball_subset_image (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ∃ p, ball p (‖deriv f 0‖ / 96) ⊆ f '' ball 0 1 := by
  rcases eq_or_ne (deriv f 0) 0 with h0 | h0
  · exact ⟨0, by simp [h0]⟩
  have hm0 : 0 < ‖deriv f 0‖ := norm_pos_iff.2 h0
  have hd : ContinuousOn (deriv f) (ball 0 1) := (hf.deriv isOpen_ball).continuousOn
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
    (nonempty_closedBall.2 (by norm_num))
    (f := fun z => (1 / 2 - ‖z‖) * ‖deriv f z‖)
    ((continuousOn_const.sub continuous_norm.continuousOn).mul
      (hd.mono (closedBall_subset_ball (by norm_num))).norm)
  have hmax' : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      (1 / 2 - ‖z‖) * ‖deriv f z‖ ≤ (1 / 2 - ‖z₀‖) * ‖deriv f z₀‖ := fun z hz =>
    hmax (mem_closedBall_zero_iff.2 hz)
  have hz₀' : ‖z₀‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hz₀
  have hge := hmax' 0 (by norm_num)
  rw [norm_zero, sub_zero] at hge
  set t : ℝ := (1 / 2 - ‖z₀‖) / 2 with ht
  set m : ℝ := t * ‖deriv f z₀‖ with hm
  have hmge : ‖deriv f 0‖ / 4 ≤ m := by
    rw [hm, ht]; linarith
  have htpos : 0 < t := by
    by_contra! h
    nlinarith [norm_nonneg (deriv f z₀)]
  have hball : ball z₀ t ⊆ ball 0 1 := fun z hz => by
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' z z₀, mem_ball_iff_norm.1 hz]
  have hder : ∀ z ∈ ball z₀ t, ‖deriv f z‖ ≤ 2 * ‖deriv f z₀‖ := fun z hz => by
    have hn : ‖z‖ ≤ ‖z₀‖ + t := by
      linarith [norm_le_norm_add_norm_sub' z z₀, mem_ball_iff_norm.1 hz]
    have h := hmax' z (by linarith)
    refine le_of_mul_le_mul_left ?_ htpos
    calc t * ‖deriv f z‖ ≤ (1 / 2 - ‖z‖) * ‖deriv f z‖ := by gcongr; linarith
      _ ≤ (1 / 2 - ‖z₀‖) * ‖deriv f z₀‖ := h
      _ = t * (2 * ‖deriv f z₀‖) := by rw [ht]; ring
  set φ : ℂ → ℂ := fun ζ => f (z₀ + (t : ℂ) * ζ) - f z₀ with hφ
  have hin : ∀ ζ ∈ ball (0 : ℂ) 1, z₀ + (t : ℂ) * ζ ∈ ball z₀ t := fun ζ hζ => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg htpos.le]
    exact mul_lt_of_lt_one_right htpos (mem_ball_zero_iff.1 hζ)
  have hφd : ∀ ζ ∈ ball (0 : ℂ) 1,
      HasDerivAt φ (deriv f (z₀ + (t : ℂ) * ζ) * t) ζ := fun ζ hζ => by
    have h1 : HasDerivAt (fun ζ => z₀ + (t : ℂ) * ζ) (t : ℂ) ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul (t : ℂ)).const_add z₀
    exact ((hf.differentiableAt (isOpen_ball.mem_nhds (hball (hin ζ hζ)))).hasDerivAt.comp ζ
      h1).sub_const (f z₀)
  have hφd' : DifferentiableOn ℂ φ (ball 0 1) := fun ζ hζ =>
    (hφd ζ hζ).differentiableAt.differentiableWithinAt
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hbd : MapsTo φ (ball 0 1) (closedBall (φ 0) (2 * m)) := fun ζ hζ => by
    have h := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (C := 2 * m) (fun x hx => (hφd x hx).differentiableAt) (fun x hx => by
        rw [(hφd x hx).deriv, norm_mul, norm_real, Real.norm_of_nonneg htpos.le, hm]
        nlinarith [hder _ (hin x hx)]) (mem_ball_self one_pos) hζ
    rw [mem_closedBall, dist_eq_norm]
    rw [sub_zero] at h
    nlinarith [mem_ball_zero_iff.1 hζ, norm_nonneg ζ]
  have hg : ∀ ζ ∈ ball (0 : ℂ) 1, ‖dslope φ 0 ζ‖ ≤ 2 * m := fun ζ hζ => by
    simpa using norm_dslope_le_div_of_mapsTo_ball hφd' hbd hζ
  have hgd : DifferentiableOn ℂ (dslope φ 0) (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).2 hφd'
  have hg0 : ‖dslope φ 0 0‖ = m := by
    rw [dslope_same, (hφd 0 (mem_ball_self one_pos)).deriv, norm_mul, norm_real,
      Real.norm_of_nonneg htpos.le, mul_zero, add_zero, hm, mul_comm]
  have hgm : MapsTo (dslope φ 0) (ball 0 1) (closedBall (dslope φ 0 0) (3 * m)) := fun ζ hζ => by
    rw [mem_closedBall_iff_norm]
    linarith [norm_sub_le (dslope φ 0 ζ) (dslope φ 0 0), hg ζ hζ]
  have hsph : ∀ ζ ∈ sphere (0 : ℂ) (1 / 6), m / 12 ≤ ‖φ ζ - φ 0‖ := fun ζ hζ => by
    have hn : ‖ζ‖ = 1 / 6 := mem_sphere_zero_iff_norm.1 hζ
    have hζ1 : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
    have h := dist_le_div_mul_dist_of_mapsTo_ball hgd hgm hζ1
    rw [dist_eq_norm, dist_eq_norm, sub_zero, hn, div_one] at h
    have h2 := norm_le_norm_add_norm_sub' (dslope φ 0 0) (dslope φ 0 ζ)
    rw [norm_sub_rev] at h2
    rw [← sub_smul_dslope φ 0 ζ, sub_zero, smul_eq_mul, norm_mul, hn]
    linarith
  have hsub : closedBall (0 : ℂ) (1 / 6) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have himg := DiffContOnCl.ball_subset_image_closedBall
    ((hφd'.mono hsub).diffContOnCl_ball subset_rfl) (by norm_num) hsph (by
      intro h
      have hev : φ =ᶠ[𝓝 (0 : ℂ)] fun _ => φ 0 := h.mono fun z hz => not_not.1 hz
      have := hev.deriv_eq
      rw [(hφd 0 (mem_ball_self one_pos)).deriv, deriv_const] at this
      rw [dslope_same, (hφd 0 (mem_ball_self one_pos)).deriv, this, norm_zero] at hg0
      linarith)
  refine ⟨f z₀, fun v hv => ?_⟩
  obtain ⟨ζ, hζ, hv'⟩ := himg (show v - f z₀ ∈ ball (φ 0) (m / 12 / 2) by
    rw [hφ0, mem_ball_zero_iff]
    linarith [mem_ball_iff_norm.1 hv])
  exact ⟨_, hball (hin ζ (hsub hζ)), by rwa [hφ, sub_left_inj] at hv'⟩

/-- A value omitted by a holomorphic injection of the unit disc is at a distance from the centre
proportional to the derivative. -/
theorem norm_deriv_le_mul_norm_sub (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (hw : w ∉ f '' ball 0 1) :
    ‖deriv f 0‖ ≤ 320 * ‖w - f 0‖ := by
  have hne : w - f 0 ≠ 0 := sub_ne_zero.2 fun h => hw ⟨0, mem_ball_self one_pos, h.symm⟩
  set g : ℂ → ℂ := fun z => (w - f z) / (w - f 0) with hg
  have hg0 : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 := fun z hz =>
    div_ne_zero (sub_ne_zero.2 fun h => hw ⟨z, hz, h.symm⟩) hne
  have hgd : DifferentiableOn ℂ g (ball 0 1) := (hf.const_sub w).div_const _
  obtain ⟨L, hL⟩ := ((hgd.deriv isOpen_ball).div hgd hg0).isExactOn_ball
  simp only [Pi.div_apply] at hL
  have hconst : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt (fun z => g z * exp (-(L z - L 0))) 0 z := fun z hz => by
    convert! ((hgd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      (((hL z hz).sub_const (L 0)).neg.cexp) using 1
    field_simp [hg0 z hz]
    ring
  have hexp : ∀ z ∈ ball (0 : ℂ) 1, g z = exp (L z - L 0) := fun z hz => by
    have h := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (f := fun z => g z * exp (-(L z - L 0)))
      (fun x hx => (hconst x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hconst x hx).deriv) hz (mem_ball_self one_pos)
    have hone : g 0 = 1 := div_self hne
    rw [sub_self, neg_zero, Complex.exp_zero, mul_one, hone, exp_neg, ← div_eq_mul_inv,
      div_eq_one_iff_eq (exp_ne_zero _)] at h
    exact h
  obtain ⟨p, hp⟩ := exists_ball_subset_image fun z hz => (hL z hz).differentiableAt.differentiableWithinAt
  have hbound : ‖deriv L 0‖ / 96 ≤ π := by
    by_contra! h
    have hnorm : ∀ s : ℂ, ‖s * (π * I)‖ = ‖s‖ * π := fun s => by
      simp [norm_real, abs_of_pos Real.pi_pos]
    obtain ⟨z, hz, hzp⟩ := hp (show p + 1 * (π * I) ∈ ball p _ by
      rw [mem_ball_iff_norm, add_sub_cancel_left, hnorm, norm_one, one_mul]; exact h)
    obtain ⟨z', hz', hzp'⟩ := hp (show p + (-1) * (π * I) ∈ ball p _ by
      rw [mem_ball_iff_norm, add_sub_cancel_left, hnorm, norm_neg, norm_one, one_mul]; exact h)
    have he : g z = g z' := by
      rw [hexp z hz, hexp z' hz', hzp, hzp',
        show p + 1 * (π * I) - L 0 = p + (-1) * (π * I) - L 0 + 2 * π * I by ring, exp_add,
        exp_two_pi_mul_I, mul_one]
    have hzz : z = z' := hinj hz hz' (by
      have := congr_arg (· * (w - f 0)) he
      simpa [hg, div_mul_cancel₀ _ hne] using this)
    subst hzz
    rw [hzp] at hzp'
    have : (π : ℂ) * I = 0 := by linear_combination hzp' / 2
    simp [Real.pi_ne_zero] at this
  have hd : deriv L 0 = -deriv f 0 / (w - f 0) := by
    have h0 : g 0 = 1 := div_self hne
    have h1 : HasDerivAt g (-deriv f 0 / (w - f 0)) 0 :=
      (((hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt).const_sub
        w).div_const _
    rw [(hL 0 (mem_ball_self one_pos)).deriv, h0, div_one, h1.deriv]
  rw [hd, norm_div, norm_neg, div_div, div_le_iff₀ (by positivity)] at hbound
  nlinarith [Real.pi_lt_d2, norm_pos_iff.2 hne]

/-- The image of a disc under a holomorphic injection contains the disc about the image of the
centre of radius proportional to the derivative and to the radius. -/
theorem ball_subset_image (hf : DifferentiableOn ℂ f (ball a R)) (hinj : InjOn f (ball a R)) :
    ball (f a) (R * ‖deriv f a‖ / 320) ⊆ f '' ball a R := by
  intro v hv
  have hR : 0 < R := by
    by_contra! h
    nlinarith [(dist_nonneg).trans_lt (mem_ball.1 hv), norm_nonneg (deriv f a)]
  have hin : ∀ ζ ∈ ball (0 : ℂ) 1, a + (R : ℂ) * ζ ∈ ball a R := fun ζ hζ => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hζ)
  have hd : HasDerivAt (fun ζ => f (a + (R : ℂ) * ζ)) (deriv f a * R) 0 := by
    have h1 : HasDerivAt (fun ζ => a + (R : ℂ) * ζ) (R : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ)).const_add a
    have h2 := (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasDerivAt
    exact (h2.comp_of_eq 0 h1 (by simp)).congr_deriv (by simp)
  by_contra hv'
  have h := norm_deriv_le_mul_norm_sub (f := fun ζ => f (a + (R : ℂ) * ζ)) (w := v)
    (hf.comp (by fun_prop) hin) (fun x hx y hy he => by
      simpa [hR.ne'] using hinj (hin x hx) (hin y hy) he)
    (by rintro ⟨ζ, hζ, rfl⟩; exact hv' ⟨_, hin ζ hζ, rfl⟩)
  rw [hd.deriv, mul_zero, add_zero, norm_mul, norm_real, Real.norm_of_nonneg hR.le] at h
  linarith [mem_ball_iff_norm.1 hv]

/-- A disc about the image of the centre which lies in the image has radius at most the derivative
times the radius: the Schwarz lemma for the inverse. -/
theorem le_mul_norm_deriv (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball a R))
    (hinj : InjOn f (ball a R)) (hd : ball (f a) d ⊆ f '' ball a R) :
    d ≤ R * ‖deriv f a‖ := by
  rcases le_or_gt d 0 with h | h
  · exact h.trans (by positivity)
  have ha := mem_ball_self hR (x := a)
  set g := invFunOn f (ball a R)
  have hga : g (f a) = a := hinj.leftInvOn_invFunOn ha
  have hgd : DifferentiableOn ℂ g (ball (f a) d) :=
    (Uniformisation.differentiableOn_invFunOn isOpen_ball hf hinj).mono hd
  have hgm : MapsTo g (ball (f a) d) (closedBall (g (f a)) R) := fun y hy => by
    rw [hga]
    exact ball_subset_closedBall (invFunOn_mem (hd hy))
  have hle := norm_deriv_le_div_of_mapsTo_ball hgd hgm h
  have hev : (g ∘ f) =ᶠ[𝓝 a] id :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds ha) hinj.leftInvOn_invFunOn
  have hcomp := (hgd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self h))).hasDerivAt.comp a
    (hf.differentiableAt (isOpen_ball.mem_nhds ha)).hasDerivAt
  have h1 : deriv g (f a) * deriv f a = 1 := by
    rw [← hcomp.deriv, hev.deriv_eq, deriv_id]
  have h2 : ‖deriv g (f a)‖ * ‖deriv f a‖ = 1 := by rw [← norm_mul, h1, norm_one]
  rw [le_div_iff₀ h] at hle
  nlinarith [norm_nonneg (deriv f a)]

/-- A holomorphic injection moves no point of a disc much less than its derivative at the centre
predicts. -/
theorem mul_norm_le_norm_sub (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖deriv f 0‖ * ‖z‖ ≤ 320 * ‖f z - f 0‖ := by
  rcases le_or_gt (‖deriv f 0‖) (320 * ‖f z - f 0‖) with h | h
  · exact (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.1 hz).le).trans h
  have hsub := ball_subset_image hf hinj
  rw [one_mul] at hsub
  have hg0 : invFunOn f (ball 0 1) (f 0) = 0 := hinj.leftInvOn_invFunOn (mem_ball_self one_pos)
  have hle := dist_le_div_mul_dist_of_mapsTo_ball
    ((Uniformisation.differentiableOn_invFunOn isOpen_ball hf hinj).mono hsub)
    (R₂ := 1) (z := f z) (fun y hy => by
      rw [hg0]
      exact ball_subset_closedBall (invFunOn_mem (hsub hy)))
    (by rw [mem_ball_iff_norm]; linarith)
  rw [hg0, hinj.leftInvOn_invFunOn hz, dist_zero_right, dist_eq_norm] at hle
  have hpos : 0 < ‖deriv f 0‖ / 320 := by
    linarith [norm_nonneg (f z - f 0)]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos] at hle
  linarith

end Kleinian.Univalent
