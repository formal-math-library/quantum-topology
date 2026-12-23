/-
The height of a roll at the end of the move of a loop, as a function of its time.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.VertexStack

/-!
# The height profile of a roll

Between the crossings of the two lanes that it joins, the height of a roll grows with the height
of its arch, which has one critical point, a nondegenerate maximum.

## Main results

* `LatticeConjectures.Skein.exists_hasDerivAt_rollTime_of_mem`: the parameter on a roll increases
  between the two crossings.
* `LatticeConjectures.Skein.iteratedDeriv_two_profile`: the second derivative of a profile at a
  critical point.
* `LatticeConjectures.Skein.deriv_deriv_roll_fst`: a roll has a nondegenerate maximum in its
  middle.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

/-- The parameter on a roll is smooth and increases between the two crossings. -/
theorem exists_hasDerivAt_rollTime_of_mem {w : ℝ} (hw : w ∈ Ioo (1 : ℝ) (31 / 10)) :
    ContDiffAt ℝ ∞ rollTime w ∧ ∃ c, 0 < c ∧ HasDerivAt rollTime c w := by
  rcases lt_or_ge w (81 / 40) with h | h
  · have hpos : 0 < 6 - w ^ 2 := by nlinarith [hw.1]
    have hev : rollTime =ᶠ[𝓝 w] fun u => -√(6 - u ^ 2) := by
      filter_upwards [Iio_mem_nhds h] with u hu using rollTime_of_le (le_of_lt hu)
    refine ⟨(((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hpos.ne').neg).congr_of_eventuallyEq
      hev, w / √(6 - w ^ 2), div_pos (by linarith [hw.1]) (sqrt_pos.2 hpos), ?_⟩
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    refine ((((hasDerivAt_id w).pow 2).const_sub 6).sqrt hpos.ne').neg.congr_deriv ?_
    simp only [id_eq, Pi.pow_apply]
    field_simp
    ring
  rcases le_or_gt w (83 / 40) with h' | h'
  · have hwin : w ∈ window := ⟨by linarith, by linarith⟩
    exact ⟨contDiffAt_rollTime hwin, exists_hasDerivAt_rollTime hwin⟩
  · have hpos : 0 < 6 - (41 / 10 - w) ^ 2 := by nlinarith [hw.2]
    have hev : rollTime =ᶠ[𝓝 w] fun u => √(6 - (41 / 10 - u) ^ 2) := by
      filter_upwards [Ioi_mem_nhds h'] with u hu using rollTime_of_ge (le_of_lt hu)
    refine ⟨((contDiffAt_const.sub ((contDiffAt_const.sub contDiffAt_id).pow 2)).sqrt
        hpos.ne').congr_of_eventuallyEq hev,
      (41 / 10 - w) / √(6 - (41 / 10 - w) ^ 2), div_pos (by linarith [hw.2]) (sqrt_pos.2 hpos), ?_⟩
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    refine ((((hasDerivAt_id w).const_sub (41 / 10)).pow 2).const_sub 6).sqrt hpos.ne'
      |>.congr_deriv
      ?_
    simp only [id_eq, Pi.pow_apply]
    field_simp
    ring

/-- Between the two crossings the parameter on a roll increases strictly. -/
theorem strictMonoOn_rollTime_Ioo : StrictMonoOn rollTime (Ioo (1 : ℝ) (31 / 10)) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hw => (exists_hasDerivAt_rollTime_of_mem hw).1.continuousAt.continuousWithinAt)
    fun w hw => by
      rw [interior_Ioo] at hw
      obtain ⟨c, hc, hd⟩ := (exists_hasDerivAt_rollTime_of_mem hw).2
      rw [hd.deriv]
      exact hc

/-- The lowering is smooth. -/
theorem contDiff_loweredHeight : ContDiff ℝ ∞ loweredHeight :=
  contDiff_id.add ((smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul contDiff_const)).mul
      ((contDiff_const.add ((contDiff_id.sub contDiff_const).div_const 16)).sub contDiff_id))

/-- The velocity of the first coordinate of a roll. -/
theorem deriv_roll_fst (ρ : ℝ) : deriv (fun v => (roll ρ v).1) =
    fun v => -(2 * v) + ρ * (cos (turning v) * deriv turning v) := by
  funext v
  refine ((((hasDerivAt_id v).pow 2).const_sub 4).add
    ((hasDerivAt_turning v).sin.const_mul ρ)).deriv.trans ?_
  simp

/-- The first coordinate of a roll is smooth. -/
theorem contDiff_roll_fst (ρ : ℝ) : ContDiff ℝ ∞ fun v => (roll ρ v).1 :=
  (contDiff_const.sub (contDiff_id.pow 2)).add
    (contDiff_const.mul (contDiff_sin.comp contDiff_turning))

/-- A roll is horizontal only in its middle. -/
theorem deriv_roll_fst_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {v : ℝ} :
    deriv (fun v => (roll ρ v).1) v = 0 ↔ v = 0 := by
  rw [deriv_roll_fst]
  refine ⟨fun h => ?_, fun h => by subst h; simp [turning_zero]⟩
  by_contra hv
  have h₁ := mul_cos_turning_neg hv
  have h₂ := deriv_turning_nonneg v
  have h₃ : v * (-(2 * v) + ρ * (cos (turning v) * deriv turning v)) = 0 := by
    simp only at h
    rw [h, mul_zero]
  nlinarith [mul_self_pos.2 hv, mul_nonneg h₂ hρ.le, mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg h₂ hρ.le) h₁.le]

/-- **A roll has a nondegenerate maximum in its middle.** -/
theorem deriv_deriv_roll_fst {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (deriv fun v => (roll ρ v).1) 0 < 0 := by
  rw [deriv_roll_fst]
  have hT : ContDiff ℝ ∞ turning := contDiff_turning
  have hT' : HasDerivAt (deriv turning) (deriv (deriv turning) 0) 0 :=
    (((contDiff_infty_iff_deriv.1 hT).2).differentiable (by simp) 0).hasDerivAt
  have h : HasDerivAt (fun v => -(2 * v) + ρ * (cos (turning v) * deriv turning v))
      (-2 + ρ * (-sin (turning 0) * deriv turning 0 * deriv turning 0 +
        cos (turning 0) * deriv (deriv turning) 0)) 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).const_mul 2).neg.add
      (((hasDerivAt_turning 0).cos.mul hT').const_mul ρ) |>.congr_deriv ?_
    ring
  rw [h.deriv, turning_zero, sin_pi_div_two, cos_pi_div_two]
  nlinarith [mul_nonneg hρ.le (mul_self_nonneg (deriv turning 0))]

/-- **A profile.** A function made from `G` by increasing changes of value and of parameter is
horizontal where `G` is, and there its second derivative is a positive multiple of that of
`G`. -/
theorem iteratedDeriv_two_profile {φ G v : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hG : ContDiff ℝ ∞ G)
    (hv : ContDiff ℝ ∞ v) {s : ℝ} (hφs : 0 < deriv φ (G (v s))) (hvs : 0 < deriv v s) :
    (deriv (fun u => φ (G (v u))) s = 0 ↔ deriv G (v s) = 0) ∧
      (deriv G (v s) = 0 → iteratedDeriv 2 (fun u => φ (G (v u))) s =
        deriv φ (G (v s)) * deriv v s ^ 2 * deriv (deriv G) (v s)) := by
  have hd : ∀ u, deriv (fun u => φ (G (v u))) u =
      deriv φ (G (v u)) * deriv v u * deriv G (v u) := fun u => by
    have h₁ := (hv.differentiable (by simp) u).hasDerivAt
    have h₂ := (hG.differentiable (by simp) (v u)).hasDerivAt
    have h₃ := (hφ.differentiable (by simp) (G (v u))).hasDerivAt
    exact (h₃.comp u (h₂.comp u h₁)).deriv.trans (by ring)
  refine ⟨?_, fun h0 => ?_⟩
  · rw [hd, mul_eq_zero, mul_eq_zero]
    exact ⟨fun h => h.resolve_left (not_or.2 ⟨hφs.ne', hvs.ne'⟩), Or.inr⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd]
    have h₁ := (hv.differentiable (by simp) s).hasDerivAt
    have hA : Differentiable ℝ fun u => deriv φ (G (v u)) * deriv v u :=
      (((contDiff_infty_iff_deriv.1 hφ).2.comp (hG.comp hv)).mul
        (contDiff_infty_iff_deriv.1 hv).2).differentiable (by simp)
    have h₂ := (((contDiff_infty_iff_deriv.1 hG).2.differentiable (by simp)) (v s)).hasDerivAt
    refine ((hA s).hasDerivAt.mul (h₂.comp s h₁)).deriv.trans ?_
    simp only [Function.comp_apply, h0]
    ring

end LatticeConjectures.Skein
