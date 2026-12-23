/-
The operator `d/dt + D` on paths in an inner product space.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A lower bound for `d/dt + D`

Let `D` be a normal operator on an inner product space, not necessarily continuous, for example a
symmetric one, and let `H` be its symmetric part.  On paths `u` with compact support `u'` and `H u`
are orthogonal in the mean, since their product is one half of the derivative of `⟪u, H u⟫`, and
`D u - H u` is orthogonal to `H u`.  So a lower bound for `H` is one for `d/dt + D`.

## Main definitions

* `FurtherProofs.InstantonKnot.IsPathBounded D D' c`: lower bounds for `d/dt + D` and its formal
  adjoint.
* `FurtherProofs.InstantonKnot.IsNormalPair D D' c`: normal operators with a lower bound for the
  symmetric part.

## Main results

* `FurtherProofs.InstantonKnot.hasDerivAt_inner_symmetric`: the derivative of `⟪u, H u⟫`.
* `FurtherProofs.InstantonKnot.IsNormalPair.isPathBounded`: the lower bounds for normal operators.
-/

open Filter MeasureTheory Module Topology
open scoped RealInnerProductSpace

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- **The derivative of `⟪u, H u⟫`** for a symmetric operator, which need not be continuous. -/
theorem hasDerivAt_inner_symmetric {H : End ℝ S} (hH : H.IsSymmetric) {u : ℝ → S} {t : ℝ} {v : S}
    (hu : HasDerivAt u v t) (hc : ContinuousAt (fun s => H (u s)) t) :
    HasDerivAt (fun s => ⟪u s, H (u s)⟫) (2 * ⟪v, H (u t)⟫) t := by
  rw [hasDerivAt_iff_tendsto_slope] at hu ⊢
  have h1 := hu.inner (𝕜 := ℝ) ((hc.tendsto.mono_left nhdsWithin_le_nhds).add_const (H (u t)))
  have h2 : ⟪v, H (u t) + H (u t)⟫ = 2 * ⟪v, H (u t)⟫ := by rw [inner_add_right, two_mul]
  rw [h2] at h1
  refine h1.congr fun s => ?_
  rw [slope_def_module, slope_def_module, real_inner_smul_left, smul_eq_mul, inner_sub_left,
    inner_add_right, inner_add_right, ← hH (u s) (u t), real_inner_comm (u t) (H (u s))]
  ring

/-- The operators `D` and `D'` are formally adjoint, and `d/dt + D` and its formal adjoint
`-d/dt + D'` are bounded below by `c` on paths with compact support. -/
structure IsPathBounded (D D' : End ℝ S) (c : ℝ) : Prop where
  inner_eq (v w : S) : ⟪D v, w⟫ = ⟪v, D' w⟫
  mul_integral_norm_sq_le {u u' : ℝ → S} (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : Continuous u')
    (hDu : Continuous fun t => D (u t)) (hDu' : Continuous fun t => D' (u t))
    (hs : HasCompactSupport u) : c ^ 2 * ∫ t, ‖u t‖ ^ 2 ≤ ∫ t, ‖u' t + D (u t)‖ ^ 2
  mul_integral_norm_sq_le_adjoint {u u' : ℝ → S} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : Continuous u') (hDu : Continuous fun t => D (u t))
    (hDu' : Continuous fun t => D' (u t)) (hs : HasCompactSupport u) :
    c ^ 2 * ∫ t, ‖u t‖ ^ 2 ≤ ∫ t, ‖u' t - D' (u t)‖ ^ 2

namespace IsPathBounded

variable {D D' : End ℝ S} {c : ℝ} (h : IsPathBounded D D' c)
include h

/-- The operators may be exchanged, up to the sign. -/
theorem neg_symm : IsPathBounded (-D') (-D) c where
  inner_eq v w := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, real_inner_comm,
      ← h.inner_eq, real_inner_comm]
  mul_integral_norm_sq_le {u u'} hu hu' hDu hDu' hs := by
    simpa only [LinearMap.neg_apply, ← sub_eq_add_neg] using
      h.mul_integral_norm_sq_le_adjoint hu hu' (hDu'.neg.congr fun t => neg_neg (D (u t)))
        (hDu.neg.congr fun t => neg_neg (D' (u t))) hs
  mul_integral_norm_sq_le_adjoint {u u'} hu hu' hDu hDu' hs := by
    simpa only [LinearMap.neg_apply, sub_neg_eq_add] using
      h.mul_integral_norm_sq_le hu hu' (hDu'.neg.congr fun t => neg_neg (D (u t)))
        (hDu.neg.congr fun t => neg_neg (D' (u t))) hs

/-- The lower bound may be made smaller. -/
theorem mono {b : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) : IsPathBounded D D' b where
  inner_eq := h.inner_eq
  mul_integral_norm_sq_le hu hu' hDu hDu' hs :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbc 2)
      (integral_nonneg fun t => by positivity)).trans (h.mul_integral_norm_sq_le hu hu' hDu hDu' hs)
  mul_integral_norm_sq_le_adjoint hu hu' hDu hDu' hs :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbc 2) (integral_nonneg fun t => by
      positivity)).trans (h.mul_integral_norm_sq_le_adjoint hu hu' hDu hDu' hs)

end IsPathBounded

/-- The operators `D` and `D'` are formally adjoint and have the same norms, so `D` is normal, and
its symmetric part is bounded below by `c`. -/
structure IsNormalPair (D D' : End ℝ S) (c : ℝ) : Prop where
  inner_eq (v w : S) : ⟪D v, w⟫ = ⟪v, D' w⟫
  norm_eq (v : S) : ‖D v‖ = ‖D' v‖
  mul_norm_le (v : S) : 2 * c * ‖v‖ ≤ ‖D v + D' v‖

/-- Symmetric operators which are bounded below. -/
theorem isNormalPair_of_isSymmetric {D : End ℝ S} (hD : D.IsSymmetric) {c : ℝ}
    (hc : ∀ v, c * ‖v‖ ≤ ‖D v‖) : IsNormalPair D D c where
  inner_eq := hD
  norm_eq _ := rfl
  mul_norm_le v := by
    rw [← two_smul ℝ (D v), norm_smul, Real.norm_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc v) zero_le_two

namespace IsNormalPair

variable {D D' : End ℝ S} {c : ℝ} (h : IsNormalPair D D' c)
include h

theorem symm : IsNormalPair D' D c where
  inner_eq v w := by rw [real_inner_comm, ← h.inner_eq, real_inner_comm]
  norm_eq v := (h.norm_eq v).symm
  mul_norm_le v := add_comm (D v) (D' v) ▸ h.mul_norm_le v

theorem neg : IsNormalPair (-D) (-D') c where
  inner_eq v w := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, h.inner_eq]
  norm_eq v := by rw [LinearMap.neg_apply, LinearMap.neg_apply, norm_neg, norm_neg, h.norm_eq]
  mul_norm_le v := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, ← neg_add, norm_neg]
    exact h.mul_norm_le v

/-- **The lower bound** for `d/dt + D` on paths with compact support. -/
theorem mul_integral_norm_sq_le (hc : 0 ≤ c) {u u' : ℝ → S} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : Continuous u') (hDu : Continuous fun t => D (u t)) (hDu' : Continuous fun t => D' (u t))
    (hs : HasCompactSupport u) : c ^ 2 * ∫ t, ‖u t‖ ^ 2 ≤ ∫ t, ‖u' t + D (u t)‖ ^ 2 := by
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hsu' : HasCompactSupport u' := (funext fun t => (hu t).deriv : deriv u = u') ▸ hs.deriv
  have hi {v w : ℝ → S} (hv : Continuous v) (hw : Continuous w) (hvs : HasCompactSupport v) :
      Integrable fun t => ⟪v t, w t⟫ := (hv.inner hw).integrable_of_hasCompactSupport <|
    hvs.mono <| Function.support_subset_iff'.2 fun t ht => by
      rw [Function.notMem_support.1 ht, inner_zero_left]
  have hi2 {v : ℝ → S} (hv : Continuous v) (hvs : HasCompactSupport v) :
      Integrable fun t => ‖v t‖ ^ 2 := by simpa using hi hv hv hvs
  have hH : (D + D').IsSymmetric := fun v w => by
    rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h.inner_eq,
      h.symm.inner_eq, add_comm]
  have hHu : Continuous fun t => (D + D') (u t) := hDu.add hDu'
  have h1 : ∫ t, 2 * ⟪u' t, (D + D') (u t)⟫ = 0 := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => hasDerivAt_inner_symmetric hH (hu t) hHu.continuousAt)
      ((hi hu' hHu hsu').const_mul 2) (hi hcu hHu hs)
  have h2 : c ^ 2 * ∫ t, ‖u t‖ ^ 2 =
      ∫ t, (c ^ 2 * ‖u t‖ ^ 2 + 2⁻¹ * (2 * ⟪u' t, (D + D') (u t)⟫)) := by
    rw [integral_add ((hi2 hcu hs).const_mul _) (((hi hu' hHu hsu').const_mul 2).const_mul _),
      integral_const_mul, integral_const_mul, h1, mul_zero, add_zero]
  rw [h2]
  refine integral_mono (((hi2 hcu hs).const_mul _).add
    (((hi hu' hHu hsu').const_mul 2).const_mul _)) (hi2 (hu'.add hDu)
      (hsu'.add (hs.comp_left (map_zero D)))) fun t => ?_
  have h3 := mul_self_le_mul_self (by positivity) (h.mul_norm_le (u t))
  have h4 := real_inner_self_nonneg (x := u' t + (2⁻¹ : ℝ) • (D (u t) - D' (u t)))
  have h5 := h.norm_eq (u t)
  simp only [← real_inner_self_eq_norm_mul_norm, ← real_inner_self_eq_norm_sq, LinearMap.add_apply,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right] at h3 h4 ⊢
  have h6 : ⟪D (u t), D (u t)⟫ = ⟪D' (u t), D' (u t)⟫ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h5]
  have h7 : (2 * c * ‖u t‖) * (2 * c * ‖u t‖) = 4 * (c ^ 2 * ⟪u t, u t⟫) := by
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [h7] at h3
  rw [real_inner_comm (D (u t)) (u' t), real_inner_comm (D' (u t)) (u' t),
    real_inner_comm (D (u t)) (D' (u t))] at *
  linarith

/-- **The lower bounds** for `d/dt + D` and its formal adjoint. -/
theorem isPathBounded (hc : 0 ≤ c) : IsPathBounded D D' c where
  inner_eq := h.inner_eq
  mul_integral_norm_sq_le := h.mul_integral_norm_sq_le hc
  mul_integral_norm_sq_le_adjoint {u u'} hu hu' hDu hDu' hs := by
    simpa only [LinearMap.neg_apply, ← sub_eq_add_neg] using
      h.symm.neg.mul_integral_norm_sq_le hc hu hu' hDu'.neg hDu.neg hs

end IsNormalPair

end FurtherProofs.InstantonKnot
