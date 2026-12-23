/-
The turning of the difference of two values of an injection of the plane.
-/
import Canon.Lemmas.HandleCalculus.LineField.PuncturedTube
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex

/-!
# Two points moved by an injection of the plane

For a continuous injection `φ` of the plane the difference `φ w - φ z` is a power of `w - z` times
the exponential of a continuous function of the two points, which is symmetric in them, and the
power is odd.  So the
turning of `φ w - φ z` exceeds the multiple of that of `w - z` by a quantity that one can move from
the point on the curve to the point looked from: curves from `a` seen from `-a` and from `-a` seen
from `a` to one far real point have nearly the same excess.

## Main statements

* `Complex.exists_sub_eq_zpow_mul_exp`: the symmetric function.
* `Complex.exists_two_point_turn`: the excesses.
-/

noncomputable section

open Set Metric
open scoped Real

namespace Complex

variable {φ : ℂ → ℂ}

/-- The difference of two values of an injection is a power of the difference of the points times
the exponential of a symmetric function. -/
theorem exists_sub_eq_zpow_mul_exp (hφ : Continuous φ) (hi : Function.Injective φ) {R : ℝ}
    (hR : 0 < R) :
    ∃ (m : ℤ) (l : ℂ × ℂ → ℂ), Odd m ∧ ContinuousOn l (univ ×ˢ (ball 0 R \ {0})) ∧
      (∀ z u, u ∈ ball 0 R \ {0} → φ (z + u) - φ z = u ^ m * exp (l (z, u))) ∧
      ∀ z u, u ∈ ball 0 R \ {0} → l (z + u, -u) = l (z, u) := by
  set S : Set (ℂ × ℂ) := univ ×ˢ (ball 0 R \ {0})
  have h0 : ∀ p ∈ S, φ (p.1 + p.2) - φ p.1 ≠ 0 := fun p hp e => by
    refine hp.2.2 (add_left_cancel (?_ : p.1 + p.2 = p.1 + 0))
    rw [add_zero]
    exact hi (sub_eq_zero.1 e)
  obtain ⟨m, l, hl, hle⟩ := exists_zpow_mul_exp (V := ℂ) convex_univ hR
    (F := fun p : ℂ × ℂ => φ (p.1 + p.2) - φ p.1)
    ((hφ.comp (continuous_fst.add continuous_snd)).sub (hφ.comp continuous_fst)).continuousOn h0
  suffices hsymm : ∀ z u, u ∈ ball 0 R \ {0} → l (z + u, -u) = l (z, u) by
    refine ⟨m, l, ?_, hl, fun z u hu => hle (z, u) ⟨mem_univ z, hu⟩, hsymm⟩
    have hu : ((R / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) R \ {0} := by
      simp [abs_of_pos hR, hR.ne', half_lt_self hR]
    set u := ((R / 2 : ℝ) : ℂ)
    have h1 := hle (0, u) ⟨mem_univ _, hu⟩
    have h2 := hle (u, -u) ⟨mem_univ _, by simpa [mem_ball_zero_iff] using hu⟩
    have e := hsymm 0 u hu
    simp only [zero_add, add_neg_cancel] at h1 h2 e
    rw [e, show φ 0 - φ u = -(φ u - φ 0) by ring, h1] at h2
    rcases Int.even_or_odd m with he | ho
    · rw [he.neg_zpow] at h2
      exact absurd (by linear_combination (-1 / 2 : ℂ) * h2) (mul_ne_zero (zpow_ne_zero m hu.2)
        (exp_ne_zero (l (0, u))))
    · exact ho
  intro z u hu
  let τ : ℂ × ℂ → ℂ × ℂ := fun p => (p.1 + p.2, -p.2)
  have hτ : MapsTo τ S S := fun p hp =>
    ⟨mem_univ _, by simpa [τ, mem_ball_zero_iff] using hp.2⟩
  have hττ : ∀ p, τ (τ p) = p := fun p => Prod.ext (by simp [τ]) (by simp [τ])
  let d : ℂ × ℂ → ℂ := fun p => l (τ p) - l p
  have hτc : Continuous τ := (continuous_fst.add continuous_snd).prodMk continuous_snd.neg
  have hdc : ContinuousOn d S := (hl.comp hτc.continuousOn hτ).sub hl
  set κ : ℂ := -((-1 : ℂ) ^ m)⁻¹
  have hd : ∀ p ∈ S, exp (d p) = κ := fun p hp => by
    have h1 := hle (τ p) (hτ hp)
    have h2 := hle p hp
    simp only [τ, add_neg_cancel_right] at h1 h2
    have hu : p.2 ≠ 0 := hp.2.2
    have hp' : (p.2 ^ m : ℂ) ≠ 0 := zpow_ne_zero _ hu
    have hm : ((-1 : ℂ) ^ m) ≠ 0 := zpow_ne_zero _ (by norm_num)
    rw [show φ p.1 - φ (p.1 + p.2) = -(φ (p.1 + p.2) - φ p.1) by ring, h2,
      show ((-p.2) ^ m : ℂ) = (-1) ^ m * p.2 ^ m by rw [← mul_zpow, neg_one_mul]] at h1
    simp only [d, τ, exp_sub, κ]
    field_simp
    refine mul_left_cancel₀ hp' ?_
    linear_combination -h1
  have hS : IsPreconnected S := by
    refine isPreconnected_univ.prod ?_
    have h := ((convex_halfSpace_re_lt (Real.log R)).isPreconnected).image exp
      continuous_exp.continuousOn
    convert h using 1
    ext w
    constructor
    · rintro ⟨hw, hw0⟩
      have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
      exact ⟨log w, by
        show (log w).re < _
        rw [log_re]
        exact Real.log_lt_log hn (mem_ball_zero_iff.1 hw), exp_log hw0⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨mem_ball_zero_iff.2 ?_, exp_ne_zero v⟩
      rw [norm_exp]
      exact (Real.lt_log_iff_exp_lt hR).1 hv
  have hp : (z, u) ∈ S := ⟨mem_univ z, hu⟩
  have hq : τ (z, u) ∈ S := hτ hp
  have hconst := log_sub_log_eq_of_isPreconnected hS hdc
    (continuousOn_const (c := log κ)) (fun q hq' => by
      rw [hd q hq', exp_log]
      exact neg_ne_zero.2 (inv_ne_zero (zpow_ne_zero _ (by norm_num)))) hp hq
  have he : d (τ (z, u)) = -d (z, u) := by simp only [d, hττ]; ring
  rw [sub_self, he] at hconst
  have h0' : d (z, u) = 0 := by
    linear_combination (-1 / 2 : ℂ) * hconst
  exact sub_eq_zero.1 h0'

/-- **Two points moved by an injection.**  Its degree `m` gives the turning of closed curves seen
from any point; and for a real point `c` beyond `a`, whose value is beyond those of the segment
between `-a` and `a`, the excesses of the curve from `a` seen from `-a` and of the curve from `-a`
seen from `a`, both ending at `c`, differ by less than `π`. -/
theorem exists_two_point_turn (hφ : Continuous φ) (hi : Function.Injective φ) {R a : ℝ}
    (ha : 0 < a) (haR : a < R) :
    ∃ m : ℤ, Odd m ∧
      (∀ (z : ℂ) (γ : unitInterval → ℂ), Continuous γ → γ 0 = γ 1 →
        (∀ t, γ t - z ∈ ball (0 : ℂ) R \ {0}) →
          (logChange fun t => φ (γ t) - φ z).im = m * (logChange fun t => γ t - z).im) ∧
      ∀ (c : ℝ) (α β : unitInterval → ℂ), a < c → c + a < R →
        (∀ x ∈ segment ℝ (-(a : ℂ)) a, ‖φ x‖ < ‖φ (c : ℂ)‖) →
        Continuous α → α 0 = a → α 1 = c → (∀ t, α t - -(a : ℂ) ∈ ball (0 : ℂ) R \ {0}) →
        Continuous β → β 0 = -(a : ℂ) → β 1 = c → (∀ t, β t - a ∈ ball (0 : ℂ) R \ {0}) →
          |((logChange fun t => φ (α t) - φ (-(a : ℂ))).im -
              m * (logChange fun t => α t - -(a : ℂ)).im) -
            ((logChange fun t => φ (β t) - φ a).im - m * (logChange fun t => β t - a).im)| <
            π := by
  have hR : 0 < R := ha.trans haR
  obtain ⟨m, l, hodd, hl, hle, hsymm⟩ := exists_sub_eq_zpow_mul_exp hφ hi hR
  have key : ∀ (z : ℂ) (γ : unitInterval → ℂ), Continuous γ →
      (∀ t, γ t - z ∈ ball (0 : ℂ) R \ {0}) → (logChange fun t => φ (γ t) - φ z).im =
        m * (logChange fun t => γ t - z).im + ((l (z, γ 1 - z)).im - (l (z, γ 0 - z)).im) := by
    intro z γ hγ hm
    have h := logChange_zpow_mul_exp (S := univ ×ˢ (ball (0 : ℂ) R \ {0}))
      (fun p hp => hp.2.2) (F := fun p : ℂ × ℂ => φ (p.1 + p.2) - φ p.1) hl
      (fun p hp => hle p.1 p.2 hp.2) (γ := fun t => (z, γ t - z))
      (continuous_const.prodMk (hγ.sub continuous_const)) fun t => ⟨mem_univ z, hm t⟩
    simp only [add_sub_cancel] at h
    rw [h]
    simp
  refine ⟨m, hodd, fun z γ hγ hloop hm => by rw [key z γ hγ hm, hloop, sub_self, add_zero],
    fun c α β hac hcR hfar hαc hα0 hα1 hαm hβc hβ0 hβ1 hβm => ?_⟩
  -- the segment, seen from the far point
  let σ : unitInterval → ℂ := fun t => (((2 * (t : ℝ) - 1) * a : ℝ) : ℂ)
  have hσc : Continuous σ := continuous_ofReal.comp (by fun_prop)
  have hb : ∀ t : unitInterval, |(2 * (t : ℝ) - 1) * a| ≤ a := fun t => by
    rw [abs_mul, abs_of_pos ha]
    exact mul_le_of_le_one_left ha.le
      (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)
  have hσm : ∀ t, σ t - c ∈ ball (0 : ℂ) R \ {0} := fun t => by
    have h := abs_le.1 (hb t)
    simp only [σ, ← ofReal_sub, mem_sdiff, mem_ball_zero_iff, norm_real, Real.norm_eq_abs,
      mem_singleton_iff, ofReal_eq_zero]
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith⟩
  have hσ0 : σ 0 = -(a : ℂ) := by simp [σ]
  have hσ1 : σ 1 = a := by simp [σ]; norm_num
  have hσseg : ∀ t, σ t ∈ segment ℝ (-(a : ℂ)) a := fun t =>
    ⟨1 - (t : ℝ), t, sub_nonneg.2 t.2.2, t.2.1, by ring, by simp [σ]; ring⟩
  have hreal : (logChange fun t => σ t - c).im = 0 := by
    have hslit : ∀ t, -1 * (σ t - c) ∈ slitPlane := fun t => by
      refine mem_slitPlane_iff.2 (.inl ?_)
      have := abs_le.1 (hb t)
      simp [σ]
      linarith
    rw [← logChange_const_mul (c := -1) (γ := fun t => σ t - c) (by norm_num)
      (hσc.sub continuous_const) fun t => (hσm t).2,
      logChange_of_mem_slitPlane (γ := fun t => -1 * (σ t - c))
        (continuous_const.mul (hσc.sub continuous_const)) hslit, sub_im, log_im, log_im]
    have h0 : ∀ t, arg (-1 * (σ t - c)) = 0 := fun t => by
      refine arg_eq_zero_iff.2 ⟨?_, by simp [σ]⟩
      have := abs_le.1 (hb t)
      simp [σ]
      linarith
    rw [h0, h0, sub_zero]
  have hsmall : |(logChange fun t => φ (σ t) - φ c).im| < π := by
    have hne : φ c ≠ 0 := fun e => by
      have := hfar _ (left_mem_segment ℝ (-(a : ℂ)) a)
      rw [e, norm_zero] at this
      linarith [norm_nonneg (φ (-(a : ℂ)))]
    have hc0 : Continuous fun t => φ (σ t) - φ c := (hφ.comp hσc).sub continuous_const
    have hn : ∀ t, φ (σ t) - φ c ≠ 0 := fun t e =>
      (hfar _ (hσseg t)).ne (by rw [sub_eq_zero.1 e])
    have hpos : ∀ t, 0 < (-(φ c)⁻¹ * (φ (σ t) - φ c)).re := fun t => by
      rw [show -(φ c)⁻¹ * (φ (σ t) - φ c) = 1 - φ (σ t) / φ c by field_simp; ring, sub_re, one_re,
        sub_pos]
      refine (re_le_norm _).trans_lt ?_
      rw [norm_div, div_lt_one (norm_pos_iff.2 hne)]
      exact hfar _ (hσseg t)
    rw [← logChange_const_mul (neg_ne_zero.2 (inv_ne_zero hne)) hc0 hn,
      logChange_of_mem_slitPlane (γ := fun t => -(φ c)⁻¹ * (φ (σ t) - φ c))
        (continuous_const.mul hc0) fun t => mem_slitPlane_iff.2 (.inl (hpos t)),
      sub_im, log_im, log_im]
    have harg : ∀ t, |arg (-(φ c)⁻¹ * (φ (σ t) - φ c))| < π / 2 := fun t =>
      abs_arg_lt_pi_div_two_iff.2 (.inl (hpos t))
    refine (abs_sub _ _).trans_lt ?_
    linarith [harg 0, harg 1]
  have hnorm : ∀ r : ℝ, 0 < r → r < R → (r : ℂ) ∈ ball (0 : ℂ) R \ {0} := fun r h1 h2 => by
    simp [abs_of_pos h1, h2, h1.ne']
  have s1 := hsymm (-(a : ℂ)) ((c + a : ℝ) : ℂ) (hnorm _ (by linarith) hcR)
  have s2 := hsymm (a : ℂ) ((c - a : ℝ) : ℂ) (hnorm _ (by linarith) (by linarith))
  have s3 := hsymm (-(a : ℂ)) ((a + a : ℝ) : ℂ) (hnorm _ (by linarith) (by linarith))
  rw [key _ α hαc hαm, key _ β hβc hβm, hα0, hα1, hβ0, hβ1]
  rw [key _ σ hσc hσm, hreal, hσ0, hσ1] at hsmall
  push_cast at s1 s2 s3
  ring_nf at s1 s2 s3 hsmall ⊢
  rw [← s1, ← s2, ← s3]
  rw [← abs_neg]
  ring_nf
  convert hsmall using 2
  ring

end Complex

end
