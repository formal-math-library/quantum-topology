/-
The fans of the product of the 2-sphere and the circle near the base points.
-/
import Canon.Lemmas.Kuperberg.FanNear
import Canon.Lemmas.Kuperberg.SphereCircle.FanArrival

/-!
# The fans near the base points

The disc at which the lines of a fan of a solid torus end lies on a sphere around the origin. Near
the base point the lines run towards this sphere, and the combing points into no angle between the
lines and its normal.

## Main results

* `Kuperberg.SphereCircle.isFanNear_fan`: the condition on a fan near the base point of a circle.
* `Kuperberg.SphereCircle.eventually_combing_ne_upper`, `eventually_combing_ne_lower`: the two
  combings.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Module
open Kuperberg.IsPresentedFraming (IsFanNear fanVelocity frameGradient_sq)

namespace Kuperberg.SphereCircle

variable {σ a ρ : ℝ} {u : EuclideanSpace ℝ (Fin 3)}

/-- The gradient of the function `shell` in the frame. -/
theorem toLp_frameGradient_shell {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (h : ∀ w : EuclideanSpace ℝ (Fin 3),
      (mfderiv model 𝓘(ℝ, ℝ) (shell u) (proj v) (mfderiv (𝓡 3) model proj v w) : ℝ) =
        2 * inner ℝ v w) :
    WithLp.toLp 2 (frameGradient frame (shell u) (proj v)) =
      (2 * ‖v‖) • (turn (proj v)).symm v := by
  ext i
  change mfderiv model 𝓘(ℝ, ℝ) (shell u) (proj v) (frame (proj v) (EuclideanSpace.single i 1)) = _
  rw [frame_proj hv]
  refine (h _).trans ?_
  rw [inner_smul_right, real_inner_comm, PiLp.smul_apply, turn_symm_apply_eq_inner,
    smul_eq_mul]
  exact (mul_assoc (2 : ℝ) _ _).symm

/-- The product of a point with the direction of the line of the fan through it. -/
theorem inner_fanLine (hσ : σ ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ v (fanLine (centre σ) v) = v 2 * (1 - ‖v‖ ^ 2) := by
  have hc := norm_centre hσ
  have h2 : (v - centre σ) 2 = v 2 := by simp [centre]
  rw [fanLine, h2, inner_sub_right, inner_smul_right, inner_smul_right,
    EuclideanSpace.inner_single_right, norm_sub_sq_real, hc, inner_sub_right,
    real_inner_self_eq_norm_sq]
  simp
  ring

/-- **The fan of a solid torus near the base point of its circle.** Here the combing is, near the
two lifts of the base point, no sum of non-negative multiples of the direction of the fan lines and
of the radial vector which points away from the sphere of radius `a` or `64 a`. -/
theorem isFanNear_fan (hσ : σ = 1 ∨ σ = -1) (hρ : ρ ^ 2 = 1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    (hcone : ∀ R, R = a ∨ R = 64 * a → ∀ᶠ v in 𝓝 (R • equator ρ 1),
      a < ‖v‖ → ‖v‖ < 64 * a → 0 < σ * v 2 → ∀ b c : ℝ, 0 ≤ b → 0 ≤ c * (1 - ‖v‖) →
        combing (proj v) ≠ b • σ • fanLine (centre σ) v + c • v) :
    IsFanNear (I := model) frame {p | 0 ≤ σ * height p} {p | σ * height p ≤ 0} σ (fan σ a)
      (circleAt a ρ 1) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ha0 : 0 < a := by linarith [ha.1]
  set u := a • equator ρ 1 with hu_def
  have hun : ‖u‖ = a := by
    rw [hu_def, norm_smul, norm_equator hρ, mul_one, Real.norm_eq_abs, abs_of_pos ha0]
  have hu : u ≠ 0 := norm_pos_iff.1 (hun ▸ ha0)
  refine ⟨shell u, contMDiffAt_shell, mfderiv_shell_ne_zero hu, ?_, fun x hx hxp => ?_⟩
  · filter_upwards [eventually_shell_eq_zero hσ2 hρ ha0 hun] with p hp hp1 hp2
    rw [image_fan hσ hρ ha] at hp2
    exact hp (not_not.1 fun h => hp2 ⟨hp1, h⟩)
  · obtain ⟨m, hm⟩ := (proj_eq_proj_iff hu (liftFan_ne_zero hσ ha x)).1 hxp.symm
    obtain ⟨l1, l2, -⟩ := liftFan_mem hσ ha x
    have ht : (64 : ℝ) ^ m = 1 ∨ (64 : ℝ) ^ m = 64 := by
      have hpos : (0 : ℝ) < 64 ^ m := zpow_pos (by norm_num) m
      rw [hm, norm_smul, hun, Real.norm_eq_abs, abs_of_pos hpos] at l1 l2
      have h1 : (64 : ℝ) ^ (0 : ℤ) ≤ 64 ^ m := by
        rw [zpow_zero]
        exact le_of_mul_le_mul_right (by rwa [one_mul]) ha0
      have h2 : (64 : ℝ) ^ m ≤ 64 ^ (1 : ℤ) := by
        rw [zpow_one]
        exact le_of_mul_le_mul_right l2 ha0
      have h1' := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 64)).1 h1
      have h2' := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 64)).1 h2
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · exact Or.inl (zpow_zero _)
      · exact Or.inr (zpow_one _)
    set t : ℝ := 64 ^ m with ht_def
    have ht0 : 0 < t := zpow_pos (by norm_num) m
    have hL : Tendsto (liftFan σ a) (𝓝[{v | 0 < σ * v 2}] x) (𝓝 (t • u)) := by
      rw [← hm]
      exact (continuous_liftFan hσ ha).continuousAt.mono_left nhdsWithin_le_nhds
    have hL' : Tendsto (fun v => t⁻¹ • liftFan σ a v) (𝓝[{v | 0 < σ * v 2}] x) (𝓝 u) := by
      have h := hL.const_smul t⁻¹
      rwa [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul] at h
    have htu : ‖t • u‖ = t * a := by rw [norm_smul, hun, Real.norm_eq_abs, abs_of_pos ht0]
    have hone : ∀ᶠ v in 𝓝 (t • u), t = 1 ∧ ‖v‖ < 1 ∨ t = 64 ∧ 1 < ‖v‖ := by
      rcases ht with h | h
      · refine (continuous_norm.continuousAt.eventually (Iio_mem_nhds ?_)).mono
          fun v hv => Or.inl ⟨h, hv⟩
        change ‖t • u‖ < 1
        rw [htu, h]
        linarith [ha.2]
      · refine (continuous_norm.continuousAt.eventually (Ioi_mem_nhds ?_)).mono
          fun v hv => Or.inr ⟨h, hv⟩
        change 1 < ‖t • u‖
        rw [htu, h]
        linarith [ha.1]
    have hcone' := hcone (t * a) (ht.imp (fun h => by rw [h, one_mul]) fun h => by rw [h])
    rw [mul_smul, ← hu_def] at hcone'
    filter_upwards [hL.eventually hcone', hL.eventually hone, hL'.eventually
      (eventually_mfderiv_shell hu), self_mem_nhdsWithin] with v hv hv1 hs hv0
    have hv2 : v 2 ≠ 0 := fun h => by simp [h] at hv0
    obtain ⟨m1, m2, m3⟩ := liftFan_mem_open hσ ha hv2
    obtain ⟨k, hk, hF, -⟩ := fanVelocity_fan hσ ha hv0
    obtain ⟨hs0, hsd, hs1, hs2⟩ := hs
    have hproj : proj (t⁻¹ • liftFan σ a v) = fan σ a v := by
      rw [ht_def, ← zpow_neg]
      exact proj_zpow_smul (liftFan_ne_zero hσ ha v) (-m)
    set W := liftFan σ a v with hW
    have hgrad : ∃ g : ℝ, 0 ≤ g * (1 - ‖W‖) ∧ WithLp.toLp 2
        (frameGradient frame (shell u ^ 2) (fan σ a v)) = g • (turn (fan σ a v)).symm W := by
      rw [← hproj, frameGradient_sq _ hsd, WithLp.toLp_smul, toLp_frameGradient_shell hs0 hs2, hs1,
        map_smul, smul_smul, smul_smul]
      refine ⟨_, ?_, rfl⟩
      have hr : ‖t⁻¹ • W‖ = t⁻¹ * ‖W‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht0)]
      have hg : 0 ≤ (‖t⁻¹ • W‖ ^ 2 - a ^ 2) * (1 - ‖W‖) := by
        rw [hr]
        rcases hv1 with ⟨h, hw⟩ | ⟨h, hw⟩ <;> rw [h]
        · exact mul_nonneg (by nlinarith) (by linarith)
        · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by linarith)
      rw [hun]
      have := mul_nonneg (mul_nonneg zero_le_four (norm_nonneg (t⁻¹ • W)))
        (mul_nonneg (inv_nonneg.2 ht0.le) hg)
      linarith
    obtain ⟨g, hg, hgrad⟩ := hgrad
    have hd : 0 < ‖W - centre σ‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (liftFan_ne_centre hσ ha v))) 2
    rw [hgrad, hF]
    refine ⟨?_, fun b c hb hc h => hv m1 m2 m3 (b * k * (‖W - centre σ‖ ^ 2)⁻¹) (c * g)
      (mul_nonneg (mul_nonneg hb hk.le) (inv_nonneg.2 hd.le)) ?_ ?_⟩
    · rw [lineUnit, inner_smul_left, inner_smul_right, ← inner_turn (fan σ a v),
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, inner_smul_right,
        inner_fanLine hσ2]
      have := mul_nonneg (mul_nonneg (mul_nonneg hk.le (inv_nonneg.2 hd.le)) m3.le)
        (mul_nonneg hg (by positivity : 0 ≤ 1 + ‖W‖))
      simp only [conj_trivial]
      linarith
    · rw [mul_assoc]
      exact mul_nonneg hc hg
    · have h1 := congrArg (turn (fan σ a v)) h
      rw [turn_single_zero, map_add, map_smul, map_smul, map_smul, map_smul, lineUnit,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h1
      refine h1.symm.trans ?_
      rw [smul_smul, smul_smul, smul_smul, smul_smul]
      congr 2
      ring

/-- Where one of the two sign tests holds, the combing is no sum of non-negative multiples of the
direction of the fan lines and of the radial vector which points to the sphere of radius one. -/
theorem combing_ne_of_sign {R R' : ℝ} {s : EuclideanSpace ℝ (Fin 3)} (hσ : σ ^ 2 = 1) (hR : 0 < R)
    (hR' : R' ∈ Icc (1 / 8 : ℝ) 8) (hs : ‖s‖ = 1)
    (hcomb : combing (proj (R • s)) = ‖combVec R' s‖⁻¹ • combVec R' s) (hp : 0 < -(σ * s 0))
    (hw : 0 < σ * s 2)
    (h : R < fanQ ∧ profilePhi R' (s 0) (s 1) * -(σ * s 0) ≤ σ * s 2 ∨ 1 < R * fanQ ∧
      0 ≤ (profilePhi R' (s 0) (s 1) + 2 * profileG R' (s 1) * s 1) * -(σ * s 0) + σ * s 2)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c * (1 - R)) :
    combing (proj (R • s)) ≠ b • σ • fanLine (centre σ) (R • s) + c • R • s := by
  intro e
  rw [hcomb] at e
  have hN : 0 < ‖combVec R' s‖ := norm_pos_iff.2 (combVec_ne_zero hR' hs)
  have e' : combVec R' s = (‖combVec R' s‖ * b) • (σ • fanLine (centre σ) (R • s)) +
      (‖combVec R' s‖ * c * R) • s := by
    rw [mul_smul, mul_assoc, mul_smul, mul_smul, ← smul_add, ← e, smul_smul,
      mul_inv_cancel₀ hN.ne', one_smul]
  obtain ⟨E₁, E₂, E₃, hD⟩ := fan_radial_equations hσ hs e'
  have hsum : (-(σ * s 0)) ^ 2 + s 1 ^ 2 + (σ * s 2) ^ 2 = 1 := by
    have := sum_sq_of_norm hs
    linear_combination this + (s 0 ^ 2 + s 2 ^ 2) * hσ
  have h0 : ‖combVec R' s‖ * b = 0 ∧ ‖combVec R' s‖ * c * R = 0 := by
    rcases h with ⟨hRq, h⟩ | ⟨hRq, h⟩
    · have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left hc (by norm_num [fanQ] at hRq; linarith)
      exact fan_radial_left hsum hR hRq hw hp (mul_nonneg hN.le hb)
        (mul_nonneg (mul_nonneg hN.le hc0) hR.le) E₁ h
    · have hc0 : c ≤ 0 := nonpos_of_mul_nonneg_left hc (by norm_num [fanQ] at hRq; linarith)
      exact fan_radial_right hsum hRq hw hp (mul_nonneg hN.le hb)
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hN.le hc0) hR.le) hD
        E₁ E₂ E₃ h
  refine combVec_ne_zero hR' hs (e'.trans ?_)
  rw [h0.1, h0.2, zero_smul, zero_smul, add_zero]

/-- A point close to the first coordinate axis, written by its length and its direction. -/
theorem eventually_exists_direction (hρ : ρ ^ 2 = 1) {R : ℝ} (hR : 0 < R) {U : Set ℝ}
    (hU : U ∈ 𝓝 R) : ∀ᶠ v in 𝓝 (R • equator ρ 1), ‖v‖ ∈ U ∧ ∃ s : EuclideanSpace ℝ (Fin 3),
      ‖s‖ = 1 ∧ v = ‖v‖ • s ∧ 0 < ρ * s 0 ∧ v 2 = ‖v‖ * s 2 := by
  have hn : ‖R • equator ρ 1‖ = R := by
    rw [norm_smul, norm_equator hρ, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  have h0 : 0 < ρ * (R • equator ρ 1) 0 := by
    have e : ρ * (R • equator ρ 1) 0 = ρ ^ 2 * R := by
      simp [equator]
      ring
    rw [e, hρ, one_mul]
    exact hR
  have hc : Continuous fun v : EuclideanSpace ℝ (Fin 3) => ρ * v 0 :=
    continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  filter_upwards [continuous_norm.continuousAt.eventually (hn.symm ▸ hU :
      U ∈ 𝓝 ‖R • equator ρ 1‖), hc.continuousAt.eventually (Ioi_mem_nhds h0)] with v hv hv0
  have hv0' : 0 < ρ * v 0 := hv0
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 fun h => by simp [h] at hv0'
  refine ⟨hv, ‖v‖⁻¹ • v, norm_smul_inv_norm (norm_pos_iff.1 hpos), ?_, ?_, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  · change 0 < ρ * (‖v‖⁻¹ * v 0)
    rw [mul_left_comm]
    exact mul_pos (inv_pos.2 hpos) hv0'
  · change v 2 = ‖v‖ * (‖v‖⁻¹ * v 2)
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- The combing near the two lifts of the base point of the upper circle. -/
theorem eventually_combing_ne_upper {R : ℝ} (hR : R = 1 / 8 ∨ R = 64 * (1 / 8)) :
    ∀ᶠ v in 𝓝 (R • equator (-1) 1), 1 / 8 < ‖v‖ → ‖v‖ < 64 * (1 / 8) → 0 < 1 * v 2 →
      ∀ b c : ℝ, 0 ≤ b → 0 ≤ c * (1 - ‖v‖) →
        combing (proj v) ≠ b • (1 : ℝ) • fanLine (centre 1) v + c • v := by
  have hU : {r : ℝ | r < 1 / 7 ∨ 5 < r} ∈ 𝓝 R :=
    ((isOpen_Iio (a := (1 / 7 : ℝ))).union isOpen_Ioi).mem_nhds
      (by rcases hR with h | h <;> rw [h] <;> norm_num)
  filter_upwards [eventually_exists_direction (ρ := -1) (by norm_num)
    (by rcases hR with h | h <;> rw [h] <;> norm_num) hU] with v hv h1 h2 h3 b c hb hc
  obtain ⟨hr, s, hs, hvs, hs0, hs2⟩ := hv
  have hpos : 0 < ‖v‖ := by linarith
  have hw : 0 < s 2 := by
    rw [one_mul, hs2] at h3
    exact (pos_iff_pos_of_mul_pos h3).1 hpos
  have hp : 0 < -(s 0) := by linarith
  have hR' : ‖v‖ ∈ Icc (1 / 8 : ℝ) 8 := ⟨h1.le, by linarith⟩
  have hsum : (-(s 0)) ^ 2 + s 1 ^ 2 + s 2 ^ 2 = 1 := by rw [neg_sq]; exact sum_sq_of_norm hs
  have key := combing_ne_of_sign (σ := 1) (R := ‖v‖) (by norm_num) hpos hR' hs
    (combing_proj hR' hs) (by rwa [one_mul]) (by rwa [one_mul]) ?_ hb hc
  · rwa [← hvs] at key
  rw [one_mul, one_mul]
  rcases hr with hr | hr
  · have h := profile_upper_inner h1.le (le_of_lt hr) hsum hw.le hp
    rw [neg_neg] at h
    exact Or.inl ⟨by norm_num [fanQ]; linarith [show ‖v‖ < 1 / 7 from hr], h⟩
  · have hr' : 5 < ‖v‖ := hr
    have h := profile_upper h1.le hR'.2 hsum hw.le hp
    rw [neg_neg] at h
    rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · linarith
    · exact Or.inr ⟨by norm_num [fanQ]; linarith, h⟩

/-- The combing near the two lifts of the base point of the lower circle. -/
theorem eventually_combing_ne_lower {R : ℝ} (hR : R = 7 / 64 ∨ R = 64 * (7 / 64)) :
    ∀ᶠ v in 𝓝 (R • equator 1 1), 7 / 64 < ‖v‖ → ‖v‖ < 64 * (7 / 64) → 0 < -1 * v 2 →
      ∀ b c : ℝ, 0 ≤ b → 0 ≤ c * (1 - ‖v‖) →
        combing (proj v) ≠ b • (-1 : ℝ) • fanLine (centre (-1)) v + c • v := by
  have hU : {r : ℝ | r < 1 / 8 ∨ 5 < r} ∈ 𝓝 R :=
    ((isOpen_Iio (a := (1 / 8 : ℝ))).union isOpen_Ioi).mem_nhds
      (by rcases hR with h | h <;> rw [h] <;> norm_num)
  filter_upwards [eventually_exists_direction (ρ := 1) (by norm_num)
    (by rcases hR with h | h <;> rw [h] <;> norm_num) hU] with v hv h1 h2 h3 b c hb hc
  obtain ⟨hr, s, hs, hvs, hs0, hs2⟩ := hv
  have hpos : 0 < ‖v‖ := by linarith
  have hw : 0 < -(s 2) := by
    rw [hs2, neg_one_mul, ← mul_neg] at h3
    exact (pos_iff_pos_of_mul_pos h3).1 hpos
  have hp : 0 < s 0 := by linarith
  have hsum : s 0 ^ 2 + s 1 ^ 2 + (-(s 2)) ^ 2 = 1 := by rw [neg_sq]; exact sum_sq_of_norm hs
  have hσ : ∀ x : ℝ, -(-1 * x) = x := fun x => by ring
  rcases hr with hr | hr
  · have hr' : ‖v‖ < 1 / 8 := hr
    have hR' : 64 * ‖v‖ ∈ Icc (1 / 8 : ℝ) 8 := ⟨by linarith, by linarith⟩
    have key := combing_ne_of_sign (σ := -1) (R := ‖v‖) (by norm_num) hpos hR' hs
      (combing_proj_inner hR' hs) (by rwa [hσ]) (by rwa [neg_one_mul]) (Or.inl
        ⟨by norm_num [fanQ]; linarith, ?_⟩) hb hc
    · rwa [← hvs] at key
    rw [hσ, neg_one_mul]
    exact profile_outer (by linarith) hR'.2 hsum hw.le hp
  · have hr' : 5 < ‖v‖ := hr
    have hR' : ‖v‖ ∈ Icc (1 / 8 : ℝ) 8 := ⟨by linarith, by linarith⟩
    have key := combing_ne_of_sign (σ := -1) (R := ‖v‖) (by norm_num) hpos hR' hs
      (combing_proj hR' hs) (by rwa [hσ]) (by rwa [neg_one_mul]) (Or.inr
        ⟨by norm_num [fanQ]; linarith, ?_⟩) hb hc
    · rwa [← hvs] at key
    rw [hσ, neg_one_mul]
    rcases profile_lower hR'.1 (by linarith) hsum hw.le hp with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · linarith
    · exact h

end Kuperberg.SphereCircle
