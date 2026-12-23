/-
The derivative of a function over `ℝ × S³` that is extended along rays.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.ClosedGradient
import Canon.Lemmas.InstantonFloer.TangentField
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Functions extended along rays

A function over the cylinder `ℝ × S³` is extended to `ℝ × ℍ` by its values along rays.  The
derivative of the extension is given by the derivatives along the frame `(∂/∂t, e₁, e₂, e₃)`.

## Main definition

* `SingularInstanton.dualForm`: the forms dual to the frame.

## Main results

* `SingularInstanton.contDiffOn_dualForm`: they are smooth away from zero.
* `SingularInstanton.hasFDerivAt_radial`: the derivative of the extension.
-/

open scoped Quaternion ContDiff RealInnerProductSpace

noncomputable section

namespace SingularInstanton

/-- The forms at the point `p` that are dual to the frame `(∂/∂t, e₁, e₂, e₃)` and zero on the
ray. -/
def dualForm (p : ℝ × ℍ[ℝ]) : Fin 4 → ℝ × ℍ[ℝ] →L[ℝ] ℝ :=
  Fin.cons (.fst ℝ ℝ ℍ[ℝ]) fun a =>
    (‖p.2‖ ^ 2)⁻¹ • innerSL ℝ (p.2 * imUnit a) ∘L .snd ℝ ℝ ℍ[ℝ]

/-- The dual forms are smooth. -/
theorem contDiffOn_dualForm (μ : Fin 4) :
    ContDiffOn ℝ ∞ (fun p => dualForm p μ) {p | p.2 ≠ 0} := by
  refine μ.cases contDiffOn_const fun a => contDiffOn_clm_apply.2 fun v => ?_
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (‖p.2‖ ^ 2)⁻¹) {p | p.2 ≠ 0} :=
    (contDiff_snd.norm_sq ℝ).contDiffOn.inv fun p hp => pow_ne_zero 2 (norm_ne_zero_iff.2 hp)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => ⟪p.2 * imUnit a, v.2⟫ :=
    (contDiff_snd.mul contDiff_const).inner ℝ contDiff_const
  exact h1.mul h2.contDiffOn

/-- The derivative of a function over `ℝ × S³` that is extended along rays. -/
theorem hasFDerivAt_radial {f : ℝ → ℍ[ℝ] → ℍ[ℝ]} {p : ℝ × ℍ[ℝ]} (hp : p.2 ≠ 0)
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2)) p) :
    HasFDerivAt (fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2))
      (∑ μ, (dualForm p μ).smulRight (alongFrame μ f p.1 (‖p.2‖⁻¹ • p.2))) p := by
  set F : ℝ × ℍ[ℝ] → ℍ[ℝ] := fun p => f p.1 (‖p.2‖⁻¹ • p.2) with hF
  have hd := hf.hasFDerivAt
  set L := fderiv ℝ F p
  have hn : 0 < ‖p.2‖ := norm_pos_iff.2 hp
  have h0 : L (1, 0) = alongFrame 0 f p.1 (‖p.2‖⁻¹ • p.2) :=
    (hd.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv.symm
  have h1 : L (0, p.2) = 0 := by
    have h2 : HasDerivAt (fun s : ℝ => F (p.1, s • p.2)) (L (0, p.2)) 1 := by
      have h3 := HasFDerivAt.comp_hasDerivAt (1 : ℝ) (f := fun s : ℝ => (p.1, s • p.2)) (l := F)
        (by rwa [one_smul]) ((hasDerivAt_const (1 : ℝ) p.1).prodMk
          ((hasDerivAt_id (1 : ℝ)).smul_const p.2))
      rwa [one_smul] at h3
    refine h2.unique ((hasDerivAt_const (1 : ℝ) (F p)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds one_pos] with s hs
    simp only [hF, norm_smul, Real.norm_of_nonneg (le_of_lt hs), mul_inv, smul_smul,
      mul_right_comm _ _ s, inv_mul_cancel₀ (ne_of_gt hs), one_mul]
  have h2 (a : Fin 3) : L (0, p.2 * imUnit a) = alongFrame a.succ f p.1 (‖p.2‖⁻¹ • p.2) := by
    have h3 : HasDerivAt (fun s : ℝ => p.2 * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))
        (p.2 * imUnit a) 0 := by
      have h4 := (((Real.hasDerivAt_cos 0).smul_const (1 : ℍ[ℝ])).add
        ((Real.hasDerivAt_sin 0).smul_const (imUnit a))).const_mul p.2
      simpa using h4
    have h4 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := F)
      (f := fun s : ℝ => (p.1, p.2 * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)))
      (by simpa using hd) ((hasDerivAt_const (0 : ℝ) p.1).prodMk h3)
    have h5 : (fun s : ℝ => F (p.1, p.2 * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))) =
        fun s : ℝ => f p.1 (‖p.2‖⁻¹ • p.2 * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)) :=
      funext fun s => by
        simp only [hF, norm_mul, norm_cos_add_sin_imUnit, mul_one, smul_mul_assoc]
    exact (congrArg (deriv · 0) h5).symm.trans h4.deriv |>.symm
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  set x := ‖p.2‖⁻¹ • p.2 with hx
  have hx1 : ‖x‖ = 1 := by rw [hx, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h3 (a : Fin 3) : ⟪x, x * imUnit a⟫ = 0 := by
    simpa using inner_self_sum_smul_mul_imUnit x (Pi.single a 1)
  have h4 := sum_inner_smul_mul_imUnit hx1 (w := v.2 - ⟪x, v.2⟫ • x) (by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx1]
    ring)
  have h5 : v = v.1 • ((1, 0) : ℝ × ℍ[ℝ]) + (⟪x, v.2⟫ * ‖p.2‖⁻¹) • ((0, p.2) : ℝ × ℍ[ℝ]) +
      ∑ a, ((‖p.2‖ ^ 2)⁻¹ * ⟪p.2 * imUnit a, v.2⟫) • ((0, p.2 * imUnit a) : ℝ × ℍ[ℝ]) := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    rw [Prod.snd_add, Prod.snd_add, Prod.snd_sum]
    simp only [Prod.smul_snd, smul_zero, zero_add, mul_smul ⟪x, v.2⟫, ← hx]
    refine (eq_add_of_sub_eq' (h4.symm.trans (Finset.sum_congr rfl fun a _ => ?_)))
    rw [inner_sub_left, inner_smul_left, h3, mul_zero, sub_zero, hx, smul_mul_assoc,
      inner_smul_right, smul_smul, real_inner_comm]
    congr 1
    ring
  conv_lhs => rw [h5]
  simp only [map_add, map_smul, map_sum, h0, h1, h2, smul_zero, add_zero,
    Fin.sum_univ_succ (n := 3)]
  rfl

end SingularInstanton
