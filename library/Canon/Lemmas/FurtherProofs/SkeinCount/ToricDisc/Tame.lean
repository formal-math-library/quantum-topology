/-
Tame almost complex structures of ℂ³ at the disc on the toric brane.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Lagrangian

/-!
# Tame structures at the disc on the toric brane

The almost complex structure with the parameter `c` is tamed by the standard symplectic form near
the disc only.  When the third coordinate is damped it is tamed everywhere, and nothing changes to
first order along the disc.

## Main definitions and results

* `SkeinCount.ToricDisc.tamed`: the structures with a damped coordinate.
* `SkeinCount.ToricDisc.isTamed_tamed`: the standard symplectic form tames them.
-/

open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SkeinCount.ToricDisc

/-- The number `b`, damped so that its product with `c` stays below `1`. -/
def damp (c : ℝ) (b : ℂ) : ℂ := (1 + c ^ 2 * ‖b‖ ^ 2)⁻¹ • b

/-- The almost complex structure with the parameter `c` and a damped third coordinate. -/
def tamed (c : ℝ) (x : ℂ × ℂ × ℂ) :
    TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x :=
  structureMap c (damp c x.2.2)

/-- The damping is smooth. -/
theorem contDiff_damp (c : ℝ) : ContDiff ℝ ∞ (damp c) :=
  ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).inv fun b => by
    positivity).smul contDiff_id

/-- To first order nothing is damped at `0`. -/
theorem hasFDerivAt_damp (c : ℝ) : HasFDerivAt (damp c) (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have h : DifferentiableAt ℝ (fun b : ℂ => (1 + c ^ 2 * ‖b‖ ^ 2)⁻¹) 0 :=
    ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).inv fun b => by
      positivity).differentiable (n := ∞) (by simp) 0
  refine (h.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv ?_
  ext v
  simp

/-- They are almost complex structures. -/
theorem isAlmostComplexStructure_tamed (c : ℝ) : IsAlmostComplexStructure (tamed c) where
  comp_self x := by
    ext1 v
    exact structureMap_structureMap c _ v
  contMDiff x₀ := (contMDiffAt_endSection_model_iff _ x₀).2
    ((contDiff_structureMap c).comp ((contDiff_damp c).comp contDiff_snd.snd)).contDiffAt

/-- The damped coordinate is small. -/
theorem abs_mul_norm_damp_le (c : ℝ) (b : ℂ) : |c| * ‖damp c b‖ ≤ 1 / 2 := by
  have h : 0 < 1 + c ^ 2 * ‖b‖ ^ 2 := by positivity
  rw [damp, norm_smul, norm_inv, Real.norm_of_nonneg h.le, mul_left_comm, inv_mul_le_iff₀ h]
  nlinarith [sq_nonneg (|c| * ‖b‖ - 1), sq_abs c]

/-- The standard form is positive on the lines of the structures with a small coordinate. -/
theorem form_structureMap_pos {c : ℝ} {b : ℂ} (h : |c| * ‖b‖ ≤ 1 / 2) {v : ℂ × ℂ × ℂ}
    (hv : v ≠ 0) : 0 < form ![v, structureMap c b v] := by
  have h1 : form ![v, structureMap c b v] =
      form ![v, Complex.I • v] - 2 * c * (conj v.2.1 * (Complex.I * b * conj v.1)).im := by
    rw [form_apply, form_apply, structureMap_apply]
    simp
    ring
  have h2 : |c * (conj v.2.1 * (Complex.I * b * conj v.1)).im| ≤ 1 / 2 * (‖v.2.1‖ * ‖v.1‖) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg c)).trans ?_
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, Complex.norm_I, one_mul]
    nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg v.2.1) (norm_nonneg v.1))]
  have h3 := form_I_mul_pos hv
  rw [form_I_mul] at h3
  rw [h1, form_I_mul]
  nlinarith [le_abs_self (c * (conj v.2.1 * (Complex.I * b * conj v.1)).im),
    sq_nonneg (‖v.2.1‖ - ‖v.1‖), sq_nonneg ‖v.2.2‖]

/-- **The standard symplectic form tames the structures.** -/
theorem isTamed_tamed (c : ℝ) : symplectic.IsTamed (tamed c) :=
  ⟨isAlmostComplexStructure_tamed c, fun x _ hv =>
    form_structureMap_pos (abs_mul_norm_damp_le c x.2.2) hv⟩

/-- For the parameter zero this is multiplication by `i`. -/
theorem tamed_zero : tamed 0 = acs 0 := by
  funext x
  ext1 v
  refine (structureMap_apply _ _ _).trans (Eq.trans ?_ (structureMap_apply _ _ _).symm)
  simp

end SkeinCount.ToricDisc
