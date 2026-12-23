/-
A finger that is born as a round circle and grows once round the circle.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.GrowingFinger
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurningWave
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Profile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The growth of a finger

The squared half width of a finger that is born as a round circle, is stretched to the finger
between two windows of radius `δ`, the second of which then runs once round the circle.

## Main definitions

* `FoamCat.KirbyColour.angleSquare`: a function on the circle that is the square near zero.
* `FoamCat.KirbyColour.fingerEnd δ t`: the place of the second window.
* `FoamCat.KirbyColour.growth ε r δ`: the squared half width.

## Main results

* `FoamCat.KirbyColour.isGrowth_growth`: the finger grows.
-/

open scoped ContDiff Topology
open Set Filter
open Lasagna.GlTwo

noncomputable section

namespace FoamCat.KirbyColour

/-- A function on the circle that is the square near zero. -/
def angleSquare (x : ℝ) : ℝ :=
  Real.smoothTransition (4 * Real.cos x - 2) * Real.arcsin (Real.sin x) ^ 2 +
    (1 - Real.smoothTransition (4 * Real.cos x - 2))

theorem periodic_angleSquare : Function.Periodic angleSquare (2 * Real.pi) := fun x => by
  simp only [angleSquare, Real.cos_periodic x, Real.sin_periodic x]

theorem contDiff_angleSquare : ContDiff ℝ ∞ angleSquare := by
  have h : ContDiff ℝ ∞ fun x => Real.smoothTransition (4 * Real.cos x - 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul Real.contDiff_cos).sub contDiff_const)
  refine (contDiff_iff_contDiffAt.2 fun x => ?_).add (contDiff_const.sub h)
  rcases le_or_gt (Real.cos x) 0 with hx | hx
  · have : (fun x => Real.smoothTransition (4 * Real.cos x - 2) * Real.arcsin (Real.sin x) ^ 2)
        =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Real.continuous_cos.continuousAt.eventually_lt_const
        (hx.trans_lt (by norm_num : (0 : ℝ) < 1 / 2))] with y hy
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h1 : Real.sin x ≠ -1 := fun e => by nlinarith [Real.sin_sq_add_cos_sq x]
    have h2 : Real.sin x ≠ 1 := fun e => by nlinarith [Real.sin_sq_add_cos_sq x]
    exact h.contDiffAt.mul (((Real.contDiffAt_arcsin h1 h2).comp x
      Real.contDiff_sin.contDiffAt).pow 2)

theorem angleSquare_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : angleSquare x = x ^ 2 := by
  have h1 : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have h2 : x ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  rw [abs_le] at hx
  rw [angleSquare, Real.smoothTransition.one_of_one_le (by linarith), Real.arcsin_sin]
  · ring
  · linarith [Real.pi_gt_three]
  · linarith [Real.pi_gt_three]

theorem le_angleSquare {c x : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) (hx : c ≤ |x|)
    (hx' : |x| ≤ Real.pi) : c ^ 2 ≤ angleSquare x := by
  have h1 := Real.smoothTransition.nonneg (4 * Real.cos x - 2)
  have h2 := Real.smoothTransition.le_one (4 * Real.cos x - 2)
  have h3 : c ^ 2 ≤ 1 := by nlinarith
  rcases h1.eq_or_lt with h | h
  · rw [angleSquare, ← h]
    linarith
  · have h4 : 0 < Real.cos x := by
      by_contra! h5
      exact h.ne' (Real.smoothTransition.zero_of_nonpos (by linarith))
    have h6 : |x| < Real.pi / 2 := by
      by_contra! h5
      rw [← Real.cos_abs] at h4
      exact h4.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le h5 (by linarith [Real.pi_pos]))
    have h7 : Real.arcsin (Real.sin x) = x :=
      Real.arcsin_sin (abs_lt.1 h6).1.le (abs_lt.1 h6).2.le
    have h8 : c ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith [abs_nonneg x]) hx |>.trans_eq (sq_abs x)
    rw [angleSquare, h7]
    nlinarith

theorem hasDerivAt_angleSquare {x : ℝ} {k : ℤ} (hx : |x - k * (2 * Real.pi)| < 1 / 2) :
    HasDerivAt angleSquare (2 * (x - k * (2 * Real.pi))) x := by
  have h1 : HasDerivAt (fun y => (y - k * (2 * Real.pi)) ^ 2) (2 * (x - k * (2 * Real.pi))) x := by
    simpa using ((hasDerivAt_id x).sub_const (k * (2 * Real.pi))).fun_pow 2
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [((continuous_id.sub continuous_const).abs.continuousAt).eventually_lt_const hx]
    with y hy
  rw [← angleSquare_of_abs_le (x := y - k * (2 * Real.pi)) (le_of_lt hy)]
  exact (periodic_angleSquare.sub_int_mul_eq k).symm

/-- Every angle is close to a multiple of the full turn. -/
theorem exists_int_abs_le_pi (x : ℝ) : ∃ k : ℤ, |x - k * (2 * Real.pi)| ≤ Real.pi := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos x (-Real.pi)
  rw [zsmul_eq_mul] at hk
  exact ⟨k, abs_le.2 ⟨hk.1, by linarith [hk.2]⟩⟩

/-- The place of the second window at a time: it rests at the angle `4 δ` until it runs once round
the circle. -/
def fingerEnd (δ t : ℝ) : ℝ := 4 * δ + (2 * Real.pi - 4 * δ) * restProfile (3 * t - 2)

/-- **The squared half width of the growing finger** at a time and an angle. -/
def growth (ε r δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - restProfile (3 * p.1 - 1)) *
      (r ^ 2 * (2 * restProfile (3 * p.1) - 1) - angleSquare (p.2 - 2 * δ) / ε ^ 2) +
    restProfile (3 * p.1 - 1) * (r ^ 2 * turningWave δ (fingerEnd δ p.1, p.2))

theorem contDiff_fingerEnd (δ : ℝ) : ContDiff ℝ ∞ (fingerEnd δ) :=
  contDiff_const.add (contDiff_const.mul (contDiff_restProfile.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem contDiff_growth (ε r δ : ℝ) : ContDiff ℝ ∞ (growth ε r δ) := by
  have h : ∀ c : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => restProfile (3 * p.1 - c) := fun c =>
    contDiff_restProfile.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => restProfile (3 * p.1) :=
    contDiff_restProfile.comp (contDiff_const.mul contDiff_fst)
  exact ((contDiff_const.sub (h 1)).mul ((contDiff_const.mul ((contDiff_const.mul h0).sub
    contDiff_const)).sub ((contDiff_angleSquare.comp (contDiff_snd.sub contDiff_const)).div_const
      _))).add ((h 1).mul (contDiff_const.mul ((contDiff_turningWave δ).comp
        (((contDiff_fingerEnd δ).comp contDiff_fst).prodMk contDiff_snd))))

variable {ε r δ : ℝ}

theorem fingerEnd_of_le {t : ℝ} (ht : 3 * t - 2 ≤ 1 / 8) : fingerEnd δ t = 4 * δ := by
  rw [fingerEnd, restProfile_of_le ht, mul_zero, add_zero]

theorem fingerEnd_of_ge {t : ℝ} (ht : 7 / 8 ≤ 3 * t - 2) : fingerEnd δ t = 2 * Real.pi := by
  rw [fingerEnd, restProfile_of_ge ht]
  ring

theorem monotone_restProfile : Monotone restProfile :=
  monotone_of_deriv_nonneg (contDiff_restProfile.differentiable (by simp)) deriv_restProfile_nonneg

theorem angleSquare_nonneg (x : ℝ) : 0 ≤ angleSquare x :=
  add_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _))
    (sub_nonneg.2 (Real.smoothTransition.le_one _))

theorem growth_of_le {t : ℝ} (h : 3 * t - 1 ≤ 1 / 8) (θ : ℝ) : growth ε r δ (t, θ) =
    r ^ 2 * (2 * restProfile (3 * t) - 1) - angleSquare (θ - 2 * δ) / ε ^ 2 := by
  simp only [growth, restProfile_of_le h]
  ring

theorem growth_of_ge {t : ℝ} (h : 7 / 8 ≤ 3 * t - 1) (θ : ℝ) :
    growth ε r δ (t, θ) = r ^ 2 * turningWave δ (fingerEnd δ t, θ) := by
  simp only [growth, restProfile_of_ge h]
  ring

theorem hasDerivAt_angleSquare_sub {θ : ℝ} {k : ℤ}
    (h : |θ - 2 * δ - k * (2 * Real.pi)| < 1 / 2) : HasDerivAt (fun x => angleSquare (x - 2 * δ))
      (2 * (θ - 2 * δ - k * (2 * Real.pi))) θ := by
  simpa using (hasDerivAt_angleSquare h).comp_sub_const θ (2 * δ)

section

variable (hδ : 0 < δ) (hδ' : δ ≤ 1 / 6)
include hδ hδ'

theorem fingerEnd_mem (t : ℝ) : fingerEnd δ t ∈ Icc (4 * δ) (2 * Real.pi) := by
  have h := restProfile_mem_Icc (3 * t - 2)
  have hp := Real.pi_gt_three
  constructor
  · have := mul_nonneg (show 0 ≤ 2 * Real.pi - 4 * δ by linarith) h.1
    unfold fingerEnd
    linarith
  · have := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ 2 * Real.pi - 4 * δ by linarith)
    unfold fingerEnd
    linarith

theorem turningWave_start_of_abs_le {x : ℝ} (hx : |x| ≤ δ) :
    turningWave δ (4 * δ, x + 2 * δ) = 1 := by
  have hp := Real.pi_gt_three
  rw [abs_le] at hx
  have h1 := turnShare_eq_half hδ (by linarith) (show δ ≤ x + 2 * δ by linarith) (by linarith)
  have h2 := turnShare_eq_half hδ (by linarith) (show δ ≤ -(x - 2 * δ) by linarith) (by linarith)
  rw [turnShare_neg] at h2
  simp only [turningWave, show x + 2 * δ - 4 * δ = x - 2 * δ by ring]
  linarith

theorem turningWave_start_of_le_abs {x : ℝ} (hx : 3 * δ ≤ |x|) (hx' : |x| ≤ Real.pi) :
    turningWave δ (4 * δ, x + 2 * δ) = -1 := by
  have hp := Real.pi_gt_three
  have key : turnShare δ (x + 2 * δ) = turnShare δ (x - 2 * δ) := by
    rcases le_abs.1 hx with h | h
    · rw [abs_of_nonneg (by linarith)] at hx'
      rw [turnShare_eq_half hδ (by linarith) (by linarith) (by linarith),
        turnShare_eq_half hδ (by linarith) (by linarith) (by linarith)]
    · rw [abs_of_nonpos (by linarith)] at hx'
      have h1 := turnShare_eq_half hδ (by linarith) (show δ ≤ -(x + 2 * δ) by linarith)
        (by linarith)
      have h2 := turnShare_eq_half hδ (by linarith) (show δ ≤ -(x - 2 * δ) by linarith)
        (by linarith)
      rw [turnShare_neg] at h1 h2
      linarith
  simp only [turningWave, show x + 2 * δ - 4 * δ = x - 2 * δ by ring, key]
  ring

theorem neg_one_le_turningWave {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : -1 ≤ turningWave δ (a, x) := by
  have := monotone_turnShare hδ (by linarith [Real.pi_gt_three]) (show x - a ≤ x by linarith)
  simp only [turningWave]
  linarith

theorem turningWave_periodic (a x : ℝ) (k : ℤ) :
    turningWave δ (a, x - k * (2 * Real.pi)) = turningWave δ (a, x) :=
  Function.Periodic.sub_int_mul_eq (f := fun x => turningWave δ (a, x))
    (turningWave_add_two_pi hδ (by linarith [Real.pi_gt_three]) a) k

/-- The round circle lies in the stretched finger. -/
theorem circle_le_wave (hε : 0 < ε) (h2 : 2 * (ε * r) ^ 2 ≤ δ ^ 2) (x : ℝ) :
    r ^ 2 - angleSquare (x - 2 * δ) / ε ^ 2 ≤ r ^ 2 * turningWave δ (4 * δ, x) := by
  obtain ⟨k, hk⟩ := exists_int_abs_le_pi (x - 2 * δ)
  have e : angleSquare (x - 2 * δ) = angleSquare (x - 2 * δ - k * (2 * Real.pi)) :=
    (periodic_angleSquare.sub_int_mul_eq k).symm
  have e' := turningWave_periodic hδ hδ' (4 * δ) x k
  rw [e, ← e']
  set y := x - 2 * δ - k * (2 * Real.pi) with hy
  rw [show x - k * (2 * Real.pi) = y + 2 * δ by rw [hy]; ring]
  rcases le_or_gt |y| δ with h | h
  · rw [turningWave_start_of_abs_le hδ hδ' h, mul_one]
    have h0 := le_angleSquare le_rfl (by norm_num) (abs_nonneg y) hk
    rw [zero_pow two_ne_zero] at h0
    linarith [div_nonneg h0 (sq_nonneg ε)]
  · have h3 := le_angleSquare hδ.le (by linarith) h.le hk
    have h4 : 2 * r ^ 2 ≤ angleSquare y / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left
      (neg_one_le_turningWave hδ hδ' (by linarith : 0 ≤ 4 * δ) (y + 2 * δ)) (sq_nonneg r)
    linarith

theorem monotone_growth (hε : 0 < ε) (h2 : 2 * (ε * r) ^ 2 ≤ δ ^ 2) (θ : ℝ) :
    Monotone fun t => growth ε r δ (t, θ) := by
  intro t t' htt
  have hp := Real.pi_gt_three
  have hm := fun c : ℝ => monotone_restProfile (show 3 * t - c ≤ 3 * t' - c by linarith)
  have h0 := monotone_restProfile (show 3 * t ≤ 3 * t' by linarith)
  have hw : ∀ {a b : ℝ}, a ≤ b → r ^ 2 * turningWave δ (a, θ) ≤ r ^ 2 * turningWave δ (b, θ) :=
    fun {a b} hab => by
      have := monotone_turnShare hδ (by linarith) (show θ - b ≤ θ - a by linarith)
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
      simp only [turningWave]
      linarith
  have h3 : r ^ 2 * (2 * restProfile (3 * t) - 1) ≤ r ^ 2 * (2 * restProfile (3 * t') - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
  have h4 : r ^ 2 * (2 * restProfile (3 * t') - 1) ≤ r ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg r) (by linarith [(restProfile_mem_Icc (3 * t')).2])
  have h5 := circle_le_wave hδ hδ' hε h2 θ
  have h6 := hw (fingerEnd_mem hδ hδ' t).1
  have h7 : r ^ 2 * turningWave δ (fingerEnd δ t, θ) ≤ r ^ 2 * turningWave δ (fingerEnd δ t', θ) :=
    hw (add_le_add_right (mul_le_mul_of_nonneg_left (hm 2) (by linarith)) _)
  have h8 := hm 1
  have h9 := restProfile_mem_Icc (3 * t - 1)
  simp only [growth]
  nlinarith [mul_nonneg (sub_nonneg.2 h9.2) (sub_nonneg.2 h3), mul_nonneg h9.1 (sub_nonneg.2 h7),
    mul_nonneg (sub_nonneg.2 h8) (sub_nonneg.2 ((sub_le_sub_right h4 _).trans
      (h5.trans (h6.trans h7))))]

/-- The derivative of the stretched finger in the angle has the sign of the distance from the
middle. -/
theorem exists_hasDerivAt_start {θ : ℝ} {k : ℤ} (hk : |θ - 2 * δ - k * (2 * Real.pi)| < 3 * δ) :
    ∃ c, HasDerivAt (fun x => turningWave δ (4 * δ, x)) c θ ∧
      (turningWave δ (4 * δ, θ) = 0 → c ≠ 0) ∧ (θ - 2 * δ - k * (2 * Real.pi) < 0 → 0 ≤ c) ∧
      (0 < θ - 2 * δ - k * (2 * Real.pi) → c ≤ 0) := by
  have hp := Real.pi_gt_three
  have hd := ((contDiff_turningWave δ).differentiable (by simp) (4 * δ, θ)).hasFDerivAt
  have hM := integral_windowBump_pos hδ (by linarith)
  set y := θ - 2 * δ - k * (2 * Real.pi) with hy
  have h1 : windowBump δ θ = windowBump δ (y + 2 * δ) := by
    rw [← (periodic_windowBump δ).sub_int_mul_eq k, hy]
    congr 1
    ring
  have h2 : windowBump δ (θ - 4 * δ) = windowBump δ (y - 2 * δ) := by
    rw [← (periodic_windowBump δ).sub_int_mul_eq k, hy]
    congr 1
    ring
  rw [abs_lt] at hk
  refine ⟨_, hd.comp_hasDerivAt θ ((hasDerivAt_const θ (4 * δ)).prodMk (hasDerivAt_id θ)),
    fun h0 => fderiv_turningWave_snd_ne_zero hδ (by linarith) (by linarith) (by linarith) h0,
    fun hneg => ?_, fun hpos => ?_⟩
  · rw [fderiv_turningWave, h1, h2, (windowBump_eq_zero_iff (x := y - 2 * δ)).2 ?_]
    · exact div_nonneg (by simpa using windowBump_nonneg _ _) hM.le
    · rw [← Real.cos_neg (y - 2 * δ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hδ.le (by linarith) (by linarith)
  · rw [fderiv_turningWave, h1, h2, (windowBump_eq_zero_iff (x := y + 2 * δ)).2 ?_]
    · exact div_nonpos_of_nonpos_of_nonneg (by simpa using windowBump_nonneg _ _) hM.le
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hδ.le (by linarith) (by linarith)

/-- The round circle has a critical point at its birth only. -/
theorem restProfile_eq_half (hε : 0 < ε) (hr : 0 < r) (hδr : 2 * (ε * r) ^ 2 ≤ δ ^ 2) {t θ : ℝ}
    (ht : 3 * t - 1 ≤ 1 / 8) (h0 : growth ε r δ (t, θ) = 0)
    (hθ : HasDerivAt (fun x => growth ε r δ (t, x)) 0 θ) : restProfile (3 * t) = 1 / 2 := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  obtain ⟨k, hk⟩ := exists_int_abs_le_pi (θ - 2 * δ)
  have hsq : angleSquare (θ - 2 * δ) = angleSquare (θ - 2 * δ - k * (2 * Real.pi)) :=
    (periodic_angleSquare.sub_int_mul_eq k).symm
  have hq := hasDerivAt_angleSquare_sub (δ := δ) (θ := θ) (k := k)
  set y := θ - 2 * δ - k * (2 * Real.pi)
  rw [growth_of_le ht, hsq] at h0
  have h1 : angleSquare y = ε ^ 2 * (r ^ 2 * (2 * restProfile (3 * t) - 1)) := by
    field_simp at h0
    linarith
  have h4 : |y| < 1 / 2 := by
    by_contra! h5
    have h6 := le_angleSquare (by norm_num) le_rfl h5 hk
    nlinarith [(restProfile_mem_Icc (3 * t)).2, mul_pos hε2 hr2]
  have h5 : HasDerivAt (fun x => growth ε r δ (t, x)) (-(2 * y / ε ^ 2)) θ := by
    simp only [growth_of_le ht]
    exact ((hq h4).div_const _).const_sub _
  have h6 : y = 0 := by
    have := hθ.unique h5
    field_simp at this
    linarith
  rw [h6, angleSquare_of_abs_le (by simp)] at h1
  have : ε ^ 2 * r ^ 2 ≠ 0 := by positivity
  field_simp at h1
  nlinarith [mul_pos hε2 hr2]

/-- Once the round circle has its size the finger is a link until it grows. -/
theorem not_hasDerivAt_of_le (hε : 0 < ε) (hr : 0 < r) (hδr : 2 * (ε * r) ^ 2 ≤ δ ^ 2) {t θ : ℝ}
    (ht : 7 / 8 ≤ 3 * t) (ht' : 3 * t - 2 ≤ 1 / 8) (h0 : growth ε r δ (t, θ) = 0) :
    ¬HasDerivAt (fun x => growth ε r δ (t, x)) 0 θ := by
  intro hθ
  have h3 : restProfile (3 * t) = 1 := restProfile_of_ge ht
  rcases le_or_gt (3 * t - 1) (1 / 8) with h | h
  · have := restProfile_eq_half hδ hδ' hε hr hδr h h0 hθ
    norm_num [h3] at this
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  obtain ⟨k, hk⟩ := exists_int_abs_le_pi (θ - 2 * δ)
  have hsq : angleSquare (θ - 2 * δ) = angleSquare (θ - 2 * δ - k * (2 * Real.pi)) :=
    (periodic_angleSquare.sub_int_mul_eq k).symm
  have hw : turningWave δ (4 * δ, θ) =
      turningWave δ (4 * δ, θ - 2 * δ - k * (2 * Real.pi) + 2 * δ) := by
    rw [← turningWave_periodic hδ hδ' _ θ k]
    congr 2
    ring
  have hq := hasDerivAt_angleSquare_sub (δ := δ) (θ := θ) (k := k)
  have hc := exists_hasDerivAt_start hδ hδ' (θ := θ) (k := k)
  set y := θ - 2 * δ - k * (2 * Real.pi)
  obtain ⟨hs0, hs1⟩ := restProfile_mem_Icc (3 * t - 1)
  simp only [growth, h3, fingerEnd_of_le ht', hw, hsq] at h0
  rcases le_or_gt (3 * δ) |y| with h4 | h4
  · rw [turningWave_start_of_le_abs hδ hδ' h4 hk] at h0
    have h5 := le_angleSquare (by linarith) (by linarith) h4 hk
    have h6 : 2 * r ^ 2 ≤ angleSquare y / ε ^ 2 := by
      rw [le_div_iff₀ hε2]
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h6)]
  obtain ⟨c, hc, hc0, hneg, hpos⟩ := hc h4
  have h5 : HasDerivAt (fun x => growth ε r δ (t, x))
      ((1 - restProfile (3 * t - 1)) * -(2 * y / ε ^ 2) + restProfile (3 * t - 1) * (r ^ 2 * c))
        θ := by
    simp only [growth, fingerEnd_of_le ht']
    exact ((((hq (by linarith)).div_const _).const_sub _).const_mul _).add
      ((hc.const_mul _).const_mul _)
  have h6 := hθ.unique h5
  set s := restProfile (3 * t - 1)
  rcases hs1.eq_or_lt with hs1 | hs1
  · rw [hs1] at h0 h6
    have h7 : turningWave δ (4 * δ, θ) = 0 := by
      rw [hw]
      nlinarith
    exact hc0 h7 (by nlinarith)
  have h7 : 0 < (1 - s) * (2 / ε ^ 2) := mul_pos (sub_pos.2 hs1) (by positivity)
  have h8 : (1 - s) * (2 / ε ^ 2) * y = s * (r ^ 2 * c) := by
    rw [eq_comm, ← sub_eq_zero]
    rw [eq_comm] at h6
    rw [← h6]
    ring
  rcases lt_trichotomy y 0 with h9 | h9 | h9
  · linarith [mul_neg_of_pos_of_neg h7 h9, mul_nonneg hs0 (mul_nonneg hr2.le (hneg h9))]
  · rw [h9, turningWave_start_of_abs_le hδ hδ' (by simpa using hδ.le),
      angleSquare_of_abs_le (by simp)] at h0
    norm_num at h0
    linarith
  · have := mul_nonneg hs0 (mul_nonneg hr2.le (neg_nonneg.2 (hpos h9)))
    linarith [mul_pos h7 h9]

/-- While the finger grows it is a link until its two ends meet. -/
theorem not_hasDerivAt_of_ge (hr : 0 < r) {t θ : ℝ} (ht : 7 / 8 ≤ 3 * t - 1)
    (ht' : fingerEnd δ t ≤ 2 * Real.pi - 2 * δ) (h0 : growth ε r δ (t, θ) = 0) :
    ¬HasDerivAt (fun x => growth ε r δ (t, x)) 0 θ := by
  intro hθ
  have hr2 := (pow_pos hr 2).ne'
  have h6 := ((contDiff_turningWave δ).differentiable (by simp) (fingerEnd δ t, θ)).hasFDerivAt
  have h9 : HasDerivAt (fun x => growth ε r δ (t, x))
      (r ^ 2 * fderiv ℝ (turningWave δ) (fingerEnd δ t, θ) (0, 1)) θ := by
    simp only [growth_of_ge ht]
    exact (HasFDerivAt.comp_hasDerivAt (l := turningWave δ) θ h6
      ((hasDerivAt_const θ _).prodMk (hasDerivAt_id' θ))).const_mul _
  rw [growth_of_ge ht] at h0
  exact fderiv_turningWave_snd_ne_zero hδ (by linarith [Real.pi_gt_three])
    (by linarith [(fingerEnd_mem hδ hδ' t).1]) ht' ((mul_eq_zero.1 h0).resolve_left hr2)
      ((mul_eq_zero.1 (hθ.unique h9).symm).resolve_left hr2)

/-- The zeros of the squared half width are regular. -/
theorem regular_growth (hε : 0 < ε) (hr : 0 < r) (h2 : 2 * (ε * r) ^ 2 ≤ δ ^ 2) {p : ℝ × ℝ}
    (h0 : growth ε r δ p = 0) : fderiv ℝ (growth ε r δ) p ≠ 0 := by
  obtain ⟨t, θ⟩ := p
  intro e
  have hp := Real.pi_gt_three
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hd := ((contDiff_growth ε r δ).differentiable (by simp) (t, θ)).hasFDerivAt
  rw [e] at hd
  have hθ : HasDerivAt (fun x => growth ε r δ (t, x)) 0 θ :=
    hd.comp_hasDerivAt θ ((hasDerivAt_const θ t).prodMk (hasDerivAt_id' θ))
  have ht : HasDerivAt (fun x => growth ε r δ (x, θ)) ((0 : ℝ × ℝ →L[ℝ] ℝ) (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (l := growth ε r δ) t hd
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t θ))
  rw [zero_apply] at ht
  rcases le_or_gt (7 / 8) (3 * t) with h | h
  · rcases le_or_gt (3 * t - 2) (1 / 8) with h' | h'
    · exact not_hasDerivAt_of_le hδ hδ' hε hr h2 h h' h0 hθ
    -- the finger grows
    rw [growth_of_ge (by linarith)] at h0
    have h4 := (mul_eq_zero.1 h0).resolve_left hr2.ne'
    have h5 : 3 * t - 2 < 7 / 8 := by
      by_contra! h5
      rw [fingerEnd_of_ge h5, turningWave_two_pi hδ (by linarith)] at h4
      exact one_ne_zero h4
    have h6 := ((contDiff_turningWave δ).differentiable (by simp) (fingerEnd δ t, θ)).hasFDerivAt
    have h7 : HasDerivAt (fingerEnd δ)
        ((2 * Real.pi - 4 * δ) * (deriv restProfile (3 * t - 2) * 3)) t := by
      have := (contDiff_restProfile.differentiable (by simp) (3 * t - 2)).hasDerivAt.comp t
        (((hasDerivAt_id' t).const_mul 3).sub_const 2)
      rw [mul_one] at this
      exact (this.const_mul _).const_add _
    have h8 : 0 < (2 * Real.pi - 4 * δ) * (deriv restProfile (3 * t - 2) * 3) :=
      mul_pos (by linarith) (mul_pos (deriv_restProfile_pos h' h5) three_pos)
    have h9 : HasDerivAt (fun x => growth ε r δ (t, x))
        (r ^ 2 * fderiv ℝ (turningWave δ) (fingerEnd δ t, θ) (0, 1)) θ := by
      simp only [growth_of_ge (show 7 / 8 ≤ 3 * t - 1 by linarith)]
      exact (HasFDerivAt.comp_hasDerivAt (l := turningWave δ) θ h6
        ((hasDerivAt_const θ _).prodMk (hasDerivAt_id' θ))).const_mul _
    have h10 : HasDerivAt (fun x => growth ε r δ (x, θ)) (r ^ 2 * fderiv ℝ (turningWave δ)
        (fingerEnd δ t, θ) ((2 * Real.pi - 4 * δ) * (deriv restProfile (3 * t - 2) * 3), 0)) t := by
      refine ((HasFDerivAt.comp_hasDerivAt (l := turningWave δ) t h6
        (h7.prodMk (hasDerivAt_const t θ))).const_mul (r ^ 2)).congr_of_eventuallyEq ?_
      filter_upwards [(show Continuous fun x : ℝ => 3 * x - 2 by fun_prop).continuousAt
        |>.eventually_const_lt h'] with x hx
      exact growth_of_ge (by linarith) θ
    have h11 := (mul_eq_zero.1 (hθ.unique h9).symm).resolve_left hr2.ne'
    have h12 := (mul_eq_zero.1 (ht.unique h10).symm).resolve_left hr2.ne'
    set v := (2 * Real.pi - 4 * δ) * (deriv restProfile (3 * t - 2) * 3)
    refine fderiv_turningWave_ne_zero hδ (by linarith) h4 (ContinuousLinearMap.ext fun x => ?_)
    have h13 : x = (x.1 / v) • ((v, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp [h8.ne']
    rw [h13, map_add, map_smul, map_smul, h11, h12]
    simp
  · -- the round circle
    have h1 := restProfile_eq_half hδ hδ' hε hr h2 (by linarith) h0 hθ
    have h7 : HasDerivAt (fun x => growth ε r δ (x, θ))
        (r ^ 2 * (2 * (deriv restProfile (3 * t) * 3))) t := by
      have h8 : HasDerivAt (fun x => restProfile (3 * x)) (deriv restProfile (3 * t) * 3) t := by
        have := (contDiff_restProfile.differentiable (by simp) (3 * t)).hasDerivAt.comp t
          ((hasDerivAt_id' t).const_mul 3)
        rwa [mul_one] at this
      refine ((((h8.const_mul 2).sub_const 1).const_mul (r ^ 2)).sub_const
        (angleSquare (θ - 2 * δ) / ε ^ 2)).congr_of_eventuallyEq ?_
      filter_upwards [(show Continuous fun x : ℝ => 3 * x by fun_prop).continuousAt
        |>.eventually_lt_const h] with x hx
      exact growth_of_le (by linarith) θ
    have h9 : 1 / 8 < 3 * t := by
      by_contra! h9
      rw [restProfile_of_le h9] at h1
      norm_num at h1
    have := mul_pos hr2 (mul_pos two_pos (mul_pos (deriv_restProfile_pos h9 h) three_pos))
    linarith [ht.unique h7]

/-- **The finger grows.** -/
theorem isGrowth_growth (hε : 0 < ε) (hr : 0 < r) (h2 : 2 * (ε * r) ^ 2 ≤ δ ^ 2) :
    IsGrowth r (growth ε r δ) where
  contDiff := contDiff_growth ε r δ
  periodic t θ := by
    have h := periodic_angleSquare (θ - 2 * δ)
    rw [sub_add_eq_add_sub] at h
    simp only [growth, h, turningWave_add_two_pi hδ (by linarith [Real.pi_gt_three])]
  monotone := monotone_growth hδ hδ' hε h2
  neg θ := by
    have h := div_nonneg (angleSquare_nonneg (θ - 2 * δ)) (sq_nonneg ε)
    have h' := pow_pos hr 2
    simp only [growth, mul_zero, zero_sub, restProfile_of_le (show (-1 : ℝ) ≤ 1 / 8 by norm_num),
      restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
    linarith
  eq_sq t ht θ := by
    simp only [growth, restProfile_of_ge (show 7 / 8 ≤ 3 * t - 1 by linarith),
      fingerEnd_of_ge (show 7 / 8 ≤ 3 * t - 2 by linarith),
      turningWave_two_pi hδ (by linarith [Real.pi_gt_three])]
    ring
  regular _ := regular_growth hδ hδ' hε hr h2

end

end FoamCat.KirbyColour

end
