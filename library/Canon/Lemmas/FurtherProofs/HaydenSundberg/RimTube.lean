/-
Tubes about the boundary circle of a twisted disc.
-/
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.FurtherProofs.HaydenSundberg.DiscTwist

/-!
# Tubes about the circle of a twist

The twist along the unit disc preserves thin tubes about the boundary circle of the disc.  On the
boundary torus of such a tube it adds a full turn along the circle for each turn about it, up to a
map that contracts.

## Main results

* `FurtherProofs.HaydenSundberg.eventually_rimTube_mem`: the tubes are as thin as one likes.
* `FurtherProofs.HaydenSundberg.discTwist_rimTube`: the twist on the tube.
* `FurtherProofs.HaydenSundberg.exists_exp_eq_mul_rimTurn`: the turns on a meridian of the tube.
-/

noncomputable section

open Set Metric Topology Filter Function
open Knot (radialShrink)

namespace FurtherProofs.HaydenSundberg

/-- The tube about the boundary circle of the unit disc, thin for large `s`. -/
def rimTube (s : ℝ) (q : Circle × ℂ) : ℂ × ℝ :=
  (q.1 * (Real.exp (radialShrink s q.2).re : ℂ), (radialShrink s q.2).im)

/-- The turn along the circle that the twist gives to a point of the tube. -/
def rimTurn (s : ℝ) (w : ℂ) : Circle := Circle.exp (twistAngle (rimTube s (1, w)))

theorem norm_rimTube_fst (s : ℝ) (q : Circle × ℂ) :
    ‖(rimTube s q).1‖ = Real.exp (radialShrink s q.2).re := by
  rw [rimTube, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Real.abs_exp]

variable {s : ℝ} (hs : 0 ≤ s)
include hs

theorem continuous_radialShrink : Continuous (radialShrink s) :=
  (Knot.contDiff_radialShrink (g := fun _ => s) contDiff_const contDiff_id fun _ => hs).continuous

theorem continuous_rimTube : Continuous (rimTube s) := by
  have h := (continuous_radialShrink hs).comp (continuous_snd (X := Circle))
  exact ((continuous_subtype_val.comp continuous_fst).mul
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (Complex.continuous_re.comp h)))).prodMk (Complex.continuous_im.comp h)

theorem injective_rimTube : Injective (rimTube s) := by
  rintro ⟨a, w⟩ ⟨b, v⟩ h
  have h1 : Real.exp (radialShrink s w).re = Real.exp (radialShrink s v).re := by
    rw [← norm_rimTube_fst s (a, w), h, norm_rimTube_fst]
  obtain rfl : w = v := Knot.radialShrink_injective hs
    (Complex.ext (Real.exp_injective h1) (congrArg Prod.snd h))
  have h2 : (a : ℂ) * (Real.exp (radialShrink s w).re : ℂ) =
    b * (Real.exp (radialShrink s w).re : ℂ) := congrArg Prod.fst h
  rw [Circle.ext (mul_right_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') h2)]

omit hs in
/-- The core of the tube is the circle. -/
theorem image_rimTube_core : rimTube s '' {q | q.2 = 0} = twistCircle := by
  ext p
  constructor
  · rintro ⟨⟨a, w⟩, rfl, rfl⟩
    exact ⟨by simp [norm_rimTube_fst], by simp [rimTube]⟩
  · intro hp
    exact ⟨(⟨p.1, mem_sphere_zero_iff_norm.2 hp.1⟩, 0), rfl,
      Prod.ext (by simp [rimTube]) (by simp [rimTube, hp.2])⟩

omit hs in
/-- The tubes are as thin as one likes. -/
theorem eventually_rimTube_mem {U : Set (ℂ × ℝ)} (hU : IsOpen U) (hc : twistCircle ⊆ U) :
    ∀ᶠ s : ℝ in atTop, ∀ q, rimTube s q ∈ U := by
  have hK : IsCompact twistCircle := by
    rw [← image_rimTube_core (s := 0), show {q : Circle × ℂ | q.2 = 0} = univ ×ˢ {0} by ext; simp]
    exact (isCompact_univ.prod isCompact_singleton).image (continuous_rimTube le_rfl)
  obtain ⟨δ, hδ, hU'⟩ := hK.exists_thickening_subset_open hU hc
  -- the distance from the core goes to zero
  have h0 : Tendsto (fun s : ℝ => Real.exp (1 / √s) - 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => 1 / √s) atTop (𝓝 0) :=
      Real.tendsto_sqrt_atTop.const_div_atTop 1
    simpa using ((Real.continuous_exp.tendsto 0).comp h1).sub_const 1
  filter_upwards [h0.eventually_lt_const hδ, eventually_gt_atTop 0] with s hs hs0 q
  refine hU' (mem_thickening_iff.2
    ⟨rimTube s (q.1, 0), image_rimTube_core.subset ⟨_, rfl, rfl⟩, ?_⟩)
  have hr : ‖radialShrink s q.2‖ < 1 / √s := by
    have := Knot.mul_normSq_radialShrink_lt hs0.le q.2
    rw [Complex.normSq_eq_norm_sq] at this
    rw [lt_div_iff₀ (Real.sqrt_pos.2 hs0)]
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [mul_pow, Real.sq_sqrt hs0.le, one_pow]
    linarith
  have hre := (abs_le.1 (Complex.abs_re_le_norm (radialShrink s q.2)))
  have hexp := Real.add_one_le_exp (1 / √s)
  refine (max_lt ?_ ?_).trans_le' (Prod.dist_eq).le
  · have : (rimTube s q).1 - (rimTube s (q.1, 0)).1 =
        q.1 * ((Real.exp (radialShrink s q.2).re - 1 : ℝ) : ℂ) := by
      simp [rimTube, mul_sub]
    rw [dist_eq_norm, this, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_lt]
    have h1 := Real.add_one_le_exp (radialShrink s q.2).re
    have h2 := Real.exp_le_exp.2 (hre.2.trans hr.le)
    constructor <;> linarith
  · have h1 := Complex.abs_im_le_norm (radialShrink s q.2)
    rw [Real.dist_eq, show (rimTube s (q.1, 0)).2 = 0 by simp [rimTube], sub_zero]
    exact h1.trans_lt (by linarith)

omit hs in
/-- **The twist on the tube.** -/
theorem discTwist_rimTube (n : ℤ) (a : Circle) (w : ℂ) :
    discTwist n (rimTube s (a, w)) = rimTube s (a * rimTurn s w ^ n, w) := by
  have h : twistAngle (rimTube s (a, w)) = twistAngle (rimTube s (1, w)) := by
    simp only [twistAngle, twistHeight, norm_rimTube_fst]
    rfl
  refine Prod.ext ?_ rfl
  rw [discTwist, h, Circle.exp_intCast_mul]
  simp only [rimTube, Circle.coe_mul, rimTurn]
  ring

/-- **The turns on a meridian.**  Once around a meridian of the tube the twist turns the points once
along the circle, backwards. -/
theorem exists_exp_eq_mul_rimTurn :
    ∃ l : C(Circle, ℝ), ∀ u : Circle, Circle.exp (l u) = u * rimTurn s u := by
  have hpos : 0 < (√(1 + s))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hu : ∀ u : Circle, radialShrink s u = ((√(1 + s))⁻¹ : ℝ) * (u : ℂ) := fun u => by
    rw [radialShrink, Circle.normSq_coe, mul_one, Complex.real_smul]
  have hre : ∀ u : Circle, (radialShrink s u).re = (√(1 + s))⁻¹ * (u : ℂ).re := fun u => by
    rw [hu, Complex.re_ofReal_mul]
  have him : ∀ u : Circle, (radialShrink s u).im = (√(1 + s))⁻¹ * (u : ℂ).im := fun u => by
    rw [hu, Complex.im_ofReal_mul]
  let p : Circle → ℂ × ℝ := fun u => rimTube s (1, u)
  have hp : Continuous p := (continuous_rimTube hs).comp (by fun_prop)
  have hlt : ∀ u : Circle, (u : ℂ).re < 0 → ‖(p u).1‖ < 1 := fun u h => by
    rw [norm_rimTube_fst, hre, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg hpos h
  have hge : ∀ u : Circle, 0 ≤ (u : ℂ).re → twistAngle (p u) = 0 := fun u h => by
    refine twistAngle_of_one_le_norm ?_
    rw [norm_rimTube_fst, hre, Real.one_le_exp_iff]
    exact mul_nonneg hpos.le h
  let l : Circle → ℝ := fun u => twistAngle (p u) + (Complex.arg (Complex.I * u) - Real.pi / 2)
  have hrc : Continuous fun u : Circle => (u : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have hic : Continuous fun u : Circle => (u : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  -- away from the top of the meridian both summands are continuous
  have harg : ∀ u : Circle, ((u : ℂ).im < 0 ∨ (u : ℂ).re ≠ 0) →
      ContinuousAt (fun u : Circle => Complex.arg (Complex.I * u) - Real.pi / 2) u := fun u h =>
    (ContinuousAt.comp (f := fun u : Circle => Complex.I * (u : ℂ))
      (Complex.continuousAt_arg (by simpa [Complex.mem_slitPlane_iff] using h))
      (continuous_const.mul continuous_subtype_val).continuousAt).sub continuousAt_const
  have hzero : ∀ u : Circle, (∀ᶠ v in 𝓝 u, twistAngle (p v) = 0) →
      ContinuousAt (fun u => twistAngle (p u)) u := fun u h =>
    continuousAt_const.congr (h.mono fun _ h => h.symm)
  have hl : Continuous l := continuous_iff_continuousAt.2 fun u => by
    rcases lt_trichotomy (u : ℂ).re 0 with h | h | h
    · exact ((contDiffAt_twistAngle (hlt u h)).continuousAt.comp hp.continuousAt).add
        (harg u (.inr h.ne))
    · rcases lt_or_ge (u : ℂ).im 0 with h' | h'
      · refine (hzero u ?_).add (harg u (.inl h'))
        filter_upwards [hic.continuousAt.eventually_lt_const h'] with v hv
        refine twistAngle_of_nonpos ?_
        show (radialShrink s v).im ≤ 0
        rw [him]
        exact mul_nonpos_of_nonneg_of_nonpos hpos.le (le_of_lt hv)
      -- at the top the jumps of the summands cancel
      · have h1 : 0 < (u : ℂ).im := h'.lt_of_ne' fun h0 =>
          u.coe_ne_zero (Complex.ext h h0)
        have hq : ContinuousAt (fun v : Circle => Complex.arg (-(Complex.I * v)) + Real.pi / 2) u :=
          (ContinuousAt.comp (f := fun v : Circle => -(Complex.I * (v : ℂ)))
            (Complex.continuousAt_arg (by simp [Complex.mem_slitPlane_iff, h1]))
            (continuous_const.mul continuous_subtype_val).neg.continuousAt).add continuousAt_const
        refine hq.congr ?_
        have hh : Continuous fun v : Circle => twistHeight (p v).1 :=
          contDiff_twistHeight.continuous.comp (continuous_fst.comp hp)
        have h0 : twistHeight (p u).1 < (p u).2 := by
          rw [twistHeight_eq_zero (by rw [norm_rimTube_fst, hre, h, mul_zero, Real.exp_zero])]
          show 0 < (radialShrink s u).im
          rw [him]
          exact mul_pos hpos h1
        filter_upwards [hh.continuousAt.eventually_lt (continuous_snd.comp hp).continuousAt h0,
          hic.continuousAt.eventually_const_lt h1] with v hv hv1
        show _ = twistAngle (p v) + (Complex.arg (Complex.I * v) - Real.pi / 2)
        rcases lt_trichotomy (v : ℂ).re 0 with h2 | h2 | h2
        · rw [twistAngle_of_twistHeight_le (hlt v h2) (le_of_lt hv),
            Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using h2)]
          ring
        · have h3 : (v : ℂ).im = 1 := by
            have := v.normSq_coe
            rw [Complex.normSq_apply, h2] at this
            nlinarith
          rw [hge v h2.ge, show Complex.I * (v : ℂ) = -1 from
            Complex.ext (by simp [h3]) (by simp [h2]), neg_neg, Complex.arg_one,
            Complex.arg_neg_one]
          ring
        · rw [hge v h2.le, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using h2)]
          ring
    · refine (hzero u ?_).add (harg u (.inr h.ne'))
      filter_upwards [hrc.continuousAt.eventually_const_lt h] with v hv using hge v (le_of_lt hv)
  refine ⟨⟨l, hl⟩, fun u => ?_⟩
  have h1 : (Complex.I * u : ℂ) = (Circle.exp (Real.pi / 2) * u : Circle) := by
    rw [Circle.coe_mul, Circle.coe_exp]
    simp
  show Circle.exp (twistAngle (p u) + _) = _
  rw [Circle.exp_add, Circle.exp_sub, h1, Circle.exp_arg, mul_comm, mul_div_cancel_left]
  rfl

end FurtherProofs.HaydenSundberg

end
