/-
The failure of a section to carry one connection to another.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform

/-!
# Sections which nearly carry one connection to another

A section `f` of norm one carries the connection `A` to `B` if and only if the form `∇f + A f - f B`
vanishes.  This form is the defect of `f`.  It is linear in `f`, so sums of sections which nearly
carry `A` to `B` nearly do so, and so do they after division by their norm.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.defect F A B f`: the form `∇f + A f - f B`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.norm_gaugeTransform_sub`: the distance of the
  transform and `B`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.defect_mul_apply`: composition.
* `FurtherProofs.InstantonKnot.QuaternionBundle.norm_defect_inv_norm_smul_le`: division by the
  norm.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A B C : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f g : M → ℍ[ℝ]} {x : M}

/-- The covariant derivative of the inverse of a section. -/
theorem deriv_inv (hf : F.IsSmoothAt f x) (h0 : f x ≠ 0) (i : Fin n) :
    F.deriv i (fun y => (f y)⁻¹) x = -((f x)⁻¹ * F.deriv i f x * (f x)⁻¹) := by
  have h1 := deriv_mul (i := i) hf.isDiffAt (isSmoothAt_inv hf h0).isDiffAt
  have h2 : (fun y => f y * (f y)⁻¹) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hf.continuousAt_norm.eventually_ne (norm_ne_zero_iff.2 h0)] with y hy
    exact mul_inv_cancel₀ (norm_ne_zero_iff.1 hy)
  rw [MetricBundle.deriv_congr_of_eventuallyEq h2, deriv_one] at h1
  rw [mul_assoc, ← mul_neg, eq_inv_mul_iff_mul_eq₀ h0]
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

variable (F) in
/-- The failure `∇f + A f - f B` of the section `f` to carry the connection `A` to `B`. -/
def defect (A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (f : M → ℍ[ℝ]) (x : M) :
    PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => F.deriv i f x + A x i * f x - f x * B x i

/-- The components of the defect. -/
theorem defect_apply (i : Fin n) :
    F.defect A B f x i = F.deriv i f x + A x i * f x - f x * B x i := rfl

/-- The transform of `A` by a section and the connection `B`. -/
theorem gaugeTransform_sub_apply (hf : f x ≠ 0) (i : Fin n) :
    F.gaugeTransform f A x i - B x i = (f x)⁻¹ * F.defect A B f x i := by
  simp only [gaugeTransform_apply, defect_apply, mul_sub, mul_add, inv_mul_cancel_left₀ hf,
    mul_assoc]
  abel

/-- **The distance of the transform of `A` and `B` is the norm of the defect.** -/
theorem norm_gaugeTransform_sub (hf : ‖f x‖ = 1) :
    ‖F.gaugeTransform f A x - B x‖ = ‖F.defect A B f x‖ := by
  have h0 : f x ≠ 0 := norm_ne_zero_iff.1 (by simp [hf])
  simp [PiLp.norm_eq_of_L2, gaugeTransform_sub_apply h0, hf]

/-- **The defect of a product.** -/
theorem defect_mul_apply (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) (i : Fin n) :
    F.defect A C (fun y => f y * g y) x i =
      F.defect A B f x i * g x + f x * F.defect B C g x i := by
  simp only [defect_apply, deriv_mul hf hg]
  noncomm_ring

/-- A section carries a connection to its transform. -/
theorem defect_gaugeTransform (hf : f x ≠ 0) : F.defect A (F.gaugeTransform f A) f x = 0 := by
  ext i : 1
  have h := gaugeTransform_sub_apply (F := F) (A := A) (B := F.gaugeTransform f A) hf i
  rw [sub_self, eq_comm, mul_eq_zero] at h
  exact h.resolve_left (inv_ne_zero hf)

/-- The inverse section carries the transform back. -/
theorem defect_gaugeTransform_inv (hd : F.IsSmoothAt f x) (hf : f x ≠ 0) :
    F.defect (F.gaugeTransform f A) A (fun y => (f y)⁻¹) x = 0 := by
  ext i : 1
  simp only [defect_apply, deriv_inv hd hf, gaugeTransform_apply, add_mul, mul_assoc,
    mul_inv_cancel₀ hf, mul_one, PiLp.zero_apply]
  abel

/-- **The distance of two transforms**, as a defect. -/
theorem norm_defect_mul_inv (hf : F.IsSmoothAt f x) (hf1 : ‖f x‖ = 1) (hg : F.IsSmoothAt g x)
    (hg1 : ‖g x‖ = 1) : ‖F.defect A B (fun y => f y * (g y)⁻¹) x‖ =
      ‖F.gaugeTransform f A x - F.gaugeTransform g B x‖ := by
  have h0 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg1])
  have h1 (i : Fin n) : F.defect A B (fun y => f y * (g y)⁻¹) x i =
      F.defect A (F.gaugeTransform g B) f x i * (g x)⁻¹ := by
    rw [defect_mul_apply (B := F.gaugeTransform g B) hf.isDiffAt (isSmoothAt_inv hg h0).isDiffAt,
      defect_gaugeTransform_inv hg h0, PiLp.zero_apply, mul_zero, add_zero]
  rw [norm_gaugeTransform_sub hf1]
  simp [PiLp.norm_eq_of_L2, h1, hg1]

/-- The defect of the product with a function. -/
theorem defect_smul {w : M → ℝ} (hw : MDifferentiableAt I 𝓘(ℝ) w x) (hf : F.IsDiffAt f x) :
    F.defect A B (fun y => w y • f y) x =
      w x • F.defect A B f x + T.tensorDeriv ℍ[ℝ] w x (f x) := by
  ext i : 1
  simp only [defect_apply, MetricBundle.deriv_smul hw hf, PiLp.add_apply, PiLp.smul_apply,
    T.tensorDeriv_apply, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
  abel

/-- The defect of a sum. -/
theorem defect_add (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) :
    F.defect A B (fun y => f y + g y) x = F.defect A B f x + F.defect A B g x := by
  ext i : 1
  simp only [defect_apply, MetricBundle.deriv_add hf hg, PiLp.add_apply]
  noncomm_ring

/-- A section divided by its norm is smooth. -/
theorem isSmoothAt_inv_norm_smul (hf : F.IsSmoothAt f x) (h0 : f x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ‖f y‖⁻¹) x ∧ F.IsSmoothAt (fun y => ‖f y‖⁻¹ • f y) x := by
  have h1 : F.read (T.index x) f x ≠ 0 := (map_ne_zero_iff _ (F.turn _ x).injective).2 h0
  have h2 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ‖f y‖⁻¹) x := by
    refine ((((contDiffAt_norm ℝ h1).inv (norm_ne_zero_iff.2 h1)).comp_contMDiffAt
      hf)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact congrArg Inv.inv ((F.turn _ y).norm_map _).symm
  exact ⟨h2, hf.smul h2⟩

/-- **Division by the norm does not increase the defect by more than the factor.** -/
theorem norm_defect_inv_norm_smul_le (hf : F.IsSmoothAt f x) (h0 : f x ≠ 0)
    (hA : ∀ i, (A x i).re = 0) (hB : ∀ i, (B x i).re = 0) :
    ‖F.defect A B (fun y => ‖f y‖⁻¹ • f y) x‖ ≤ ‖f x‖⁻¹ * ‖F.defect A B f x‖ := by
  obtain ⟨hφ, hg⟩ := isSmoothAt_inv_norm_smul hf h0
  set g : M → ℍ[ℝ] := fun y => ‖f y‖⁻¹ • f y with hgf
  set D := F.defect A B g x with hD
  have h1 (i : Fin n) : ⟪D i, g x⟫ = 0 := by
    have h2 : (fun y => ⟪g y, g y⟫) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hf.continuousAt_norm.eventually_ne (norm_ne_zero_iff.2 h0)] with y hy
      rw [real_inner_self_eq_norm_sq, hgf, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy,
        one_pow]
    have h3 := MetricBundle.frameDeriv_inner (i := i) hg.isDiffAt hg.isDiffAt
    have h4 : frameDeriv T.frame i (fun y => ⟪g y, g y⟫) x = 0 := by
      rw [← frameDeriv_fun_const T.frame i (1 : ℝ) x]
      exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (T.frame i x)) h2.mfderiv_eq
    rw [h4, real_inner_comm, ← two_mul, eq_comm, mul_eq_zero, or_iff_right two_ne_zero] at h3
    have h5 (u v : ℍ[ℝ]) (hv : v.re = 0) : ⟪v * u, u⟫ = 0 := by
      rw [Quaternion.inner_def, mul_assoc, Quaternion.self_mul_star]
      simp [hv]
    have h6 (u v : ℍ[ℝ]) (hv : v.re = 0) : ⟪u * v, u⟫ = 0 := by
      simp [Quaternion.inner_def, hv]
      ring
    rw [hD, defect_apply, inner_sub_left, inner_add_left, h5 _ _ (hA i), h6 _ _ (hB i), add_zero,
      sub_zero, real_inner_comm]
    exact h3
  have h2 : D = ‖f x‖⁻¹ • F.defect A B f x + T.tensorDeriv ℍ[ℝ] (fun y => ‖f y‖⁻¹) x (f x) :=
    defect_smul (hφ.mdifferentiableAt (by simp)) hf.isDiffAt
  have h3 : ⟪D, T.tensorDeriv ℍ[ℝ] (fun y => ‖f y‖⁻¹) x (f x)⟫ = 0 := by
    refine (PiLp.inner_apply _ _).trans (Finset.sum_eq_zero fun i _ => ?_)
    have h4 : f x = ‖f x‖ • g x := by
      rw [hgf, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
    rw [T.tensorDeriv_apply, h4, smul_smul, real_inner_smul_right, h1, mul_zero]
  have h4 : ‖D‖ * ‖D‖ ≤ ‖D‖ * (‖f x‖⁻¹ * ‖F.defect A B f x‖) := by
    rw [← real_inner_self_eq_norm_mul_norm]
    nth_rw 2 [h2]
    rw [inner_add_right, h3, add_zero]
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [norm_smul, norm_inv, norm_norm]
  rcases (norm_nonneg D).eq_or_lt with h5 | h5
  · rw [← h5]
    positivity
  · exact le_of_mul_le_mul_left h4 h5

end FurtherProofs.InstantonKnot.QuaternionBundle
