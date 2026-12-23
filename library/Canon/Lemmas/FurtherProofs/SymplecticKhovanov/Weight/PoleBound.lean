/-
The maximum principle for functions of the disc with one pole.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Functions of the disc with one pole

Let a function of the closed unit disc be at most `r` on the boundary, holomorphic where it is larger
than `r`, and have a pole of order at most `m` at one point.  Then it is at most `r` divided by the
`m`-th power of the holomorphic function of modulus one on the boundary that vanishes at this point.

## Main results

* `SymplecticKhovanov.norm_sub_pow_mul_norm_le`: the bound.
-/

open Set Metric Filter Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace SymplecticKhovanov

/-- The factor `1 - conj a * z` is bounded from below on the closed disc. -/
theorem one_sub_norm_le {a z : ℂ} (hz : ‖z‖ ≤ 1) : 1 - ‖a‖ ≤ ‖1 - conj a * z‖ := by
  have h1 := norm_sub_norm_le (1 : ℂ) (conj a * z)
  rw [norm_one, norm_mul, RCLike.norm_conj] at h1
  exact (sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg a) hz) 1).trans h1

/-- The quotient of the two factors has modulus at most one. -/
theorem norm_sub_le_norm_one_sub {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖z - a‖ ≤ ‖1 - conj a * z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg a) ha.le
  have h2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  rw [← normSq_eq_norm_sq, normSq_apply] at h1 h2
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The maximum principle with a pole.** -/
theorem norm_sub_pow_mul_norm_le {f : ℂ → F} {a : ℂ} (ha : ‖a‖ < 1) {r : ℝ} {m : ℕ}
    (hc : ContinuousOn f (closedBall 0 1 \ {a})) (hb : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ r)
    (hd : ∀ z ∈ ball (0 : ℂ) 1, z ≠ a → r < ‖f z‖ → DifferentiableAt ℂ f z)
    (hp : ∃ C, ∀ᶠ z in 𝓝[≠] a, ‖z - a‖ ^ m * ‖f z‖ ≤ C) {z : ℂ} (hz : ‖z‖ ≤ 1) (hza : z ≠ a) :
    ‖z - a‖ ^ m * ‖f z‖ ≤ r * ‖1 - conj a * z‖ ^ m := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (hb 1 norm_one)
  have ha' : 0 < 1 - ‖a‖ := sub_pos.2 ha
  have hpos {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 < ‖1 - conj a * w‖ := ha'.trans_le (one_sub_norm_le hw)
  have hne {w : ℂ} (hw : ‖w‖ ≤ 1) : 1 - conj a * w ≠ 0 := norm_pos_iff.1 (hpos hw)
  have hq {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖w - a‖ ^ m ≤ ‖1 - conj a * w‖ ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_one_sub ha hw) m
  have small {w : ℂ} (hw : ‖w‖ ≤ 1) (hf : ‖f w‖ ≤ r) :
      ‖w - a‖ ^ m * ‖f w‖ ≤ r * ‖1 - conj a * w‖ ^ m := by
    rw [mul_comm r]
    exact mul_le_mul (hq hw) hf (norm_nonneg _) (by positivity)
  rcases le_or_gt ‖f z‖ r with h | hfz
  · exact small hz h
  set Ω : Set ℂ := (ball (0 : ℂ) 1 \ {a}) ∩ (fun w => ‖f w‖) ⁻¹' Ioi r with hΩ
  have hzb : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact hz.lt_of_ne fun h => hfz.not_ge (hb z h)
  have hopen : IsOpen Ω :=
    (hc.norm.mono (sdiff_subset_sdiff_left ball_subset_closedBall)).isOpen_inter_preimage
      (isOpen_ball.sdiff isClosed_singleton) isOpen_Ioi
  have hcl : closure Ω ⊆ closedBall 0 1 :=
    closure_minimal (fun w hw => ball_subset_closedBall hw.1.1) isClosed_closedBall
  have hbdd : Bornology.IsBounded Ω :=
    (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun w hw => hw.1.1
  -- a functional of norm one makes the function scalar
  obtain ⟨ℓ, hℓ, hℓz⟩ := exists_dual_vector'' ℂ (f z)
  set φ : ℂ → ℂ := fun w => ((w - a) / (1 - conj a * w)) ^ m * ℓ (f w) with hφ
  have hφn (w : ℂ) : ‖φ w‖ = ‖w - a‖ ^ m / ‖1 - conj a * w‖ ^ m * ‖ℓ (f w)‖ := by
    simp only [hφ, norm_mul, norm_pow, norm_div, div_pow]
  have hφle {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖φ w‖ ≤ ‖w - a‖ ^ m * ‖f w‖ / ‖1 - conj a * w‖ ^ m := by
    rw [hφn, div_mul_eq_mul_div]
    have := (ℓ.le_opNorm (f w)).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ)
    gcongr
  have hφr {w : ℂ} (hw : ‖w‖ ≤ 1) (hf : ‖f w‖ ≤ r) : ‖φ w‖ ≤ r :=
    (hφle hw).trans ((div_le_iff₀ (pow_pos (hpos hw) m)).2 (small hw hf))
  have hcont : ContinuousOn φ (closedBall 0 1 \ {a}) :=
    (((continuousOn_id.sub continuousOn_const).div (by fun_prop) fun w hw =>
      hne (mem_closedBall_zero_iff.1 hw.1)).pow m).mul (ℓ.continuous.comp_continuousOn hc)
  obtain ⟨C, hC⟩ := hp
  have hpole : Tendsto (fun w => ‖w - a‖) (𝓝[closure Ω] a) (𝓝 0) := by
    have h1 : ContinuousWithinAt (fun w => ‖w - a‖) (closure Ω) a := by fun_prop
    simpa [ContinuousWithinAt] using h1
  -- the powers of the scalar function, times a factor that vanishes at the pole
  have key (k : ℕ) : ‖φ z‖ ^ (k + 1) * ‖z - a‖ ≤ r ^ (k + 1) * 2 := by
    have hdc : DiffContOnCl ℂ (fun w => φ w ^ (k + 1) * (w - a)) Ω := by
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · have h1 := hne (mem_ball_zero_iff.1 hw.1.1).le
        have h2 := hd w hw.1.1 hw.1.2 hw.2
        have h3 : DifferentiableAt ℂ (fun w => 1 - conj a * w) w := by fun_prop
        refine DifferentiableAt.differentiableWithinAt ?_
        exact (((((differentiableAt_id.sub_const a).div h3 h1).pow m).mul
          (ℓ.differentiableAt.comp w h2)).pow _).mul (differentiableAt_id.sub_const a)
      · rcases eq_or_ne w a with rfl | hwa
        · have h1 : ∀ᶠ v in 𝓝[closure Ω] w, ‖φ v ^ (k + 1) * (v - w)‖ ≤
              (C / (1 - ‖w‖) ^ m) ^ (k + 1) * ‖v - w‖ := by
            have h2 : ∀ᶠ v in 𝓝 w, v ≠ w → ‖v - w‖ ^ m * ‖f v‖ ≤ C := eventually_nhdsWithin_iff.1 hC
            filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with v hv hv'
            rcases eq_or_ne v w with rfl | hne'
            · simp
            have h3 := mem_closedBall_zero_iff.1 (hcl hv')
            rw [norm_mul, norm_pow]
            gcongr
            have h4 : 0 ≤ C := le_trans (by positivity) (hv hne')
            refine (hφle h3).trans (div_le_div₀ h4 (hv hne') (pow_pos ha' m) ?_)
            exact pow_le_pow_left₀ ha'.le (one_sub_norm_le h3) m
          have h2 : Tendsto (fun v => φ v ^ (k + 1) * (v - w)) (𝓝[closure Ω] w) (𝓝 0) :=
            squeeze_zero_norm' h1 (by simpa using hpole.const_mul _)
          simpa [ContinuousWithinAt] using h2
        · have h1 : ContinuousWithinAt φ (closure Ω) w := by
            refine (hcont w ⟨hcl hw, hwa⟩).mono_of_mem_nhdsWithin ?_
            exact inter_mem (mem_of_superset self_mem_nhdsWithin hcl)
              (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hwa))
          exact (h1.pow _).mul (by fun_prop)
    have h1 : ‖φ z ^ (k + 1) * (z - a)‖ ≤ r ^ (k + 1) * 2 := by
      refine norm_le_of_forall_mem_frontier_norm_le hbdd hdc (fun w hw => ?_)
        (subset_closure ⟨⟨hzb, hza⟩, hfz⟩)
      have hw1 := mem_closedBall_zero_iff.1 (hcl (frontier_subset_closure hw))
      rw [norm_mul, norm_pow]
      rcases eq_or_ne w a with rfl | hwa
      · simp only [sub_self, norm_zero, mul_zero]
        positivity
      have h2 : ‖f w‖ ≤ r := by
        rcases hw1.eq_or_lt with h | h
        · exact hb w h
        · by_contra hlt
          exact (hopen.frontier_eq ▸ hw).2 ⟨⟨mem_ball_zero_iff.2 h, hwa⟩, not_le.1 hlt⟩
      have h3 : ‖w - a‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      have := hφr hw1 h2
      gcongr
    rwa [norm_mul, norm_pow] at h1
  -- so the scalar function is at most `r`
  have hle : ‖φ z‖ ≤ r := by
    by_contra hlt
    rw [not_le] at hlt
    have hza' : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hza)
    rcases hr.eq_or_lt with h0 | h0
    · have h1 := key 0
      rw [← h0] at h1 hlt
      simp only [zero_add, pow_one, zero_mul] at h1
      exact h1.not_gt (mul_pos hlt hza')
    · have h1 : 1 < ‖φ z‖ / r := (one_lt_div h0).2 hlt
      obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt h1).eventually_gt_atTop (2 / ‖z - a‖)
        |>.exists_forall_of_atTop
      have h2 := hk (k + 1) k.le_succ
      rw [div_pow, div_lt_div_iff₀ hza' (pow_pos h0 _)] at h2
      exact (key k).not_gt (by rwa [mul_comm] at h2)
  have h1 : ‖ℓ (f z)‖ = ‖f z‖ := by rw [hℓz]; simp
  rw [hφn, h1, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (hpos hz) m)] at hle
  exact hle

end SymplecticKhovanov
