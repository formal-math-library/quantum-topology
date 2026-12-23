/-
The Cauchy transform of vector-valued functions on the plane, in smooth families.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Plane

/-!
# The Cauchy transform in families

The Cauchy transform of a smooth function with compact support is smooth, jointly with the
parameters, and its `∂̄` is the function.

## Main results

* `FurtherTheory.Faithful.dzbar_cauchyTransform`
* `FurtherTheory.Faithful.contDiffAt_cauchyTransform`
-/

open Complex Set Filter Topology MeasureTheory LowDimensionalTopology.TwistedHodge
open StableMappingClass.Moduli
open scoped ContDiff Real

noncomputable section

namespace FurtherTheory.Faithful

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The Cauchy transform of a function on the plane. -/
def cauchyTransform (g : ℂ → V) (z : ℂ) : V :=
  ∫ w, ((π : ℂ)⁻¹ * w⁻¹) • g (z - w)

/-- The Cauchy transform as an integral against the kernel `1 / (z - w)`. -/
theorem cauchyTransform_eq (g : ℂ → V) (z : ℂ) :
    cauchyTransform g z = ∫ w, ((π : ℂ)⁻¹ * (z - w)⁻¹) • g w := by
  rw [cauchyTransform, ← integral_sub_left_eq_self _ volume z]
  simp only [sub_sub_cancel]

/-- The kernel is locally integrable. -/
theorem locallyIntegrable_cauchyKernel : LocallyIntegrable fun w : ℂ => (π : ℂ)⁻¹ * w⁻¹ :=
  locallyIntegrable_inv.smul (π : ℂ)⁻¹

/-- The Cauchy transform is a convolution. -/
theorem cauchyTransform_eq_convolution (g : ℂ → V) : cauchyTransform g =
    convolution (fun w : ℂ => (π : ℂ)⁻¹ * w⁻¹) g (ContinuousLinearMap.lsmul ℝ ℂ) volume :=
  rfl

/-- The Cauchy transform of a smooth function with compact support is smooth. -/
theorem contDiff_cauchyTransform {g : ℂ → V} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (cauchyTransform g) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℂ) locallyIntegrable_cauchyKernel hg

/-- The Cauchy transform commutes with functionals. -/
theorem clm_cauchyTransform [CompleteSpace V] {g : ℂ → V} (hg : Continuous g)
    (hc : HasCompactSupport g) (L : V →L[ℂ] ℂ) (z : ℂ) :
    L (cauchyTransform g z) = (π : ℂ)⁻¹ * ∫ w, L (g (z - w)) / w := by
  rw [cauchyTransform, ← L.integral_comp_comm, ← integral_const_mul]
  · refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [map_smul, smul_eq_mul]
    ring
  · exact locallyIntegrable_cauchyKernel.integrable_smul_right_of_hasCompactSupport
      (hg.comp (continuous_const.sub continuous_id)) (hc.comp_homeomorph (Homeomorph.subLeft z))

/-- **The Cauchy transform is a right inverse of `∂̄`.** -/
theorem dzbar_cauchyTransform [CompleteSpace V] {g : ℂ → V} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (z : ℂ) : dzbar (cauchyTransform g) z = g z := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun L => ?_
  have hL : ContDiff ℝ ∞ fun w => L (g w) := (L.restrictScalars ℝ).contDiff.comp hg
  obtain ⟨u, -, hu, hu'⟩ := exists_wirtingerBar_eq hL (hc.comp_left (map_zero L))
  rw [← (dz_clm L ((contDiff_cauchyTransform hg hc).differentiable (by simp) z)).2, ← hu,
    ← dzbar_eq_wirtingerBar]
  exact congrArg (fun f => dzbar f z) (funext fun w => by
    rw [clm_cauchyTransform hg.continuous hc, hu'])

/-- **The Cauchy transform of a smooth family is a smooth family.** -/
theorem contDiffAt_cauchyTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ → V} {x₀ : E} {K : Set ℂ} (hK : IsCompact K) (h0 : ∀ x, ∀ z ∉ K, g x z = 0)
    (hg : ∀ z ∈ K, ContDiffAt ℝ ∞ (Function.uncurry g) (x₀, z)) (y : ℂ) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ => cauchyTransform (g p.1) p.2) (x₀, y) := by
  refine contDiffAt_infty.2 fun n => ?_
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ K, ContDiffAt ℝ n (Function.uncurry g) (x, z) :=
    hK.eventually_forall_of_forall_eventually
      (P := fun x z => ContDiffAt ℝ n (Function.uncurry g) (x, z)) fun z hz =>
        ((hg z hz).of_le (by exact_mod_cast le_top)).eventually (by simp)
  obtain ⟨s, hs, hso, hx₀⟩ := eventually_nhds_iff.1 h1
  have h2 : ContDiffOn ℝ n (Function.uncurry g) (s ×ˢ univ) := fun p hp => by
    by_cases hz : p.2 ∈ K
    · exact (hs p.1 hp.1 p.2 hz).contDiffWithinAt
    · refine (ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := 0)) ?_).contDiffWithinAt
      filter_upwards [continuousAt_snd.eventually (hK.isClosed.isOpen_compl.mem_nhds hz)] with q hq
      exact h0 q.1 q.2 hq
  have h3 := contDiffOn_convolution_right_with_param (n := n) (ContinuousLinearMap.lsmul ℝ ℂ) hso hK
    (fun x z _ hz => h0 x z hz) locallyIntegrable_cauchyKernel h2
  exact h3.contDiffAt ((hso.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ y⟩)

end FurtherTheory.Faithful

end
