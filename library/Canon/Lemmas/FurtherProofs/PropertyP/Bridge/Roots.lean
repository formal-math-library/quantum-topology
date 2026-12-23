/-
Roots of maps to the complex numbers without zeros.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Homotopy.Lifting

/-!
# Roots of complex functions

If two complex functions without zeros are homotopic through such functions, then their quotient
is a square.  The root is as smooth as the functions.

## Main results

* `FurtherProofs.PropertyP.contMDiffAt_of_sq_mul_eq`: continuous roots are smooth.
* `FurtherProofs.PropertyP.exists_continuous_sq_mul_eq`,
  `FurtherProofs.PropertyP.exists_sq_mul_eq`: roots of the quotient of homotopic functions.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {n : ℕ∞ω} {F G r : W → ℂ} {w : W}

/-- **Continuous roots are smooth.** -/
theorem contMDiffAt_of_sq_mul_eq (hr : ContinuousAt r w) (h : ∀ᶠ x in 𝓝 w, r x ^ 2 * F x = G x)
    (hG0 : G w ≠ 0) (hF : ContMDiffAt I 𝓘(ℝ, ℂ) n F w) (hG : ContMDiffAt I 𝓘(ℝ, ℂ) n G w) :
    ContMDiffAt I 𝓘(ℝ, ℂ) n r w := by
  have h0 : r w ^ 2 * F w ≠ 0 := by rwa [h.self_of_nhds]
  have hr0 : r w ≠ 0 := fun h1 => h0 (by simp [h1])
  have hF0 : F w ≠ 0 := fun h1 => h0 (by simp [h1])
  have h1 : ∀ᶠ x in 𝓝 w, r x = r w * (G x * (r w ^ 2 * F x)⁻¹) ^ (2⁻¹ : ℂ) := by
    have h2 : ContinuousAt (fun x => (r x / r w).re) w :=
      Complex.continuous_re.continuousAt.comp (hr.div_const _)
    filter_upwards [h, hF.continuousAt.eventually_ne hF0,
      h2.eventually_const_lt (show 0 < (r w / r w).re by simp [hr0])] with x hx hFx hx0
    have h3 : G x * (r w ^ 2 * F x)⁻¹ = (r x / r w) ^ 2 := by
      rw [← hx]
      field_simp
    rw [h3, Complex.sq_cpow_two_inv hx0, mul_div_cancel₀ _ hr0]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
  have h2 : AnalyticAt ℂ (fun z : ℂ => z ^ (2⁻¹ : ℂ)) (G w * (r w ^ 2 * F w)⁻¹) := by
    refine analyticAt_id.cpow analyticAt_const ?_
    rw [h.self_of_nhds, id, mul_inv_cancel₀ hG0]
    exact Complex.one_mem_slitPlane
  have h3 : ContDiffAt ℝ n (fun p : ℂ × ℂ => r w * (p.2 * (r w ^ 2 * p.1)⁻¹) ^ (2⁻¹ : ℂ))
      (F w, G w) :=
    contDiffAt_const.mul ((h2.contDiffAt.restrict_scalars ℝ).comp (F w, G w)
      (contDiffAt_snd.mul ((contDiffAt_const.mul contDiffAt_fst).inv h0)))
  exact h3.contMDiffAt.comp w (f := fun x => (F x, G x)) (hF.prodMk_space hG)

/-- The last map of a homotopy without zeros is the product of the first one with a square. -/
theorem exists_continuous_sq_mul_eq {W : Type*} [TopologicalSpace W] {K : ℝ × W → ℂ}
    (hK : ContinuousOn K (Icc 0 1 ×ˢ univ)) (hK0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, K (t, w) ≠ 0) :
    ∃ r : W → ℂ, Continuous r ∧ ∀ w, r w ^ 2 * K (0, w) = K (1, w) := by
  have h0 (w) : K (0, w) ≠ 0 := hK0 0 (left_mem_Icc.2 zero_le_one) w
  have hc : Continuous fun w => K (0, w) := hK.comp_continuous (f := fun w => ((0 : ℝ), w))
    (by fun_prop) fun w => ⟨left_mem_Icc.2 zero_le_one, mem_univ w⟩
  have hKc : Continuous fun p : unitInterval × W => K (p.1, p.2) :=
    hK.comp_continuous (by fun_prop) fun p => ⟨p.1.2, mem_univ _⟩
  let L : C(unitInterval × W, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨K (p.1, p.2) / K (0, p.2), div_ne_zero (hK0 _ p.1.2 _) (h0 _)⟩,
      (hKc.div (hc.comp continuous_snd) fun p => h0 _).subtype_mk _⟩
  have hL (w) : L (0, w) = ⟨Complex.exp (ContinuousMap.const W (0 : ℂ) w), Complex.exp_ne_zero _⟩ :=
    Subtype.ext (by simp [L, h0])
  set l := Complex.isCoveringMap_exp.liftHomotopy L (.const W 0) hL
  have hl (w) : Complex.exp (l (1, w)) = K (1, w) / K (0, w) :=
    (congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts L (.const W 0) hL)
      (1, w))).trans (by simp [L])
  refine ⟨fun w => Complex.exp (l (1, w) / 2), by fun_prop, fun w => ?_⟩
  rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, hl,
    div_mul_cancel₀ _ (h0 w)]

/-- **Roots of homotopic functions.**  Let `F` and `G` be the ends of a homotopy `K` without zeros.
Then `G` is the product of `F` with a square. -/
theorem exists_sq_mul_eq {K : ℝ × W → ℂ} (hK : ContinuousOn K (Icc 0 1 ×ˢ univ))
    (hK0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, K (t, w) ≠ 0) (hF : ∀ w, K (0, w) = F w)
    (hG : ∀ w, K (1, w) = G w) :
    ∃ r : W → ℂ, Continuous r ∧ (∀ w, r w ^ 2 * F w = G w) ∧ ∀ n w,
      ContMDiffAt I 𝓘(ℝ, ℂ) n F w → ContMDiffAt I 𝓘(ℝ, ℂ) n G w → ContMDiffAt I 𝓘(ℝ, ℂ) n r w := by
  obtain ⟨r, hr, h⟩ := exists_continuous_sq_mul_eq hK hK0
  simp only [hF, hG] at h
  exact ⟨r, hr, h, fun n w hFw hGw => contMDiffAt_of_sq_mul_eq hr.continuousAt (.of_forall h)
    (hG w ▸ hK0 1 (right_mem_Icc.2 zero_le_one) w) hFw hGw⟩

end FurtherProofs.PropertyP
