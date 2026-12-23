/-
Almost holomorphic maps to a hermitian space.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SliceStokes
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Almost holomorphic maps to a hermitian space

The standard symplectic form is positive on two vectors that almost span a complex line.  So a map
of a surface to a hermitian space that is almost holomorphic outside a ball, with boundary outside a
larger ball and area zero, satisfies the conditions for monotonicity, for the square of the norm.

## Main results

* `FurtherProofs.OoguriVafa.sq_norm_add_sq_norm_le`: the form on an almost complex line.
* `FurtherProofs.OoguriVafa.exists_hasPrimitiveBeyond`: the conditions for monotonicity.
-/

open Manifold Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The standard symplectic form is at most the product of the lengths. -/
theorem abs_apply_le {τ : V [⋀^Fin 2]→L[ℝ] ℝ} (hτ : ∀ v w : V, τ ![v, w] = (inner ℂ v w).im)
    (v w : V) : |τ ![v, w]| ≤ ‖v‖ * ‖w‖ :=
  (hτ v w).symm ▸ (Complex.abs_im_le_norm _).trans (norm_inner_le_norm v w)

/-- On two vectors that almost span a complex line the standard symplectic form bounds the squares
of the lengths. -/
theorem sq_norm_add_sq_norm_le {τ : V [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ v w : V, τ ![v, w] = (inner ℂ v w).im) {v w : V}
    (h : ‖w - Complex.I • v‖ ≤ 1 / 2 * ‖v‖) : ‖w‖ ^ 2 + ‖v‖ ^ 2 ≤ 7 * τ ![v, w] := by
  have h1 : ‖w‖ ≤ 3 / 2 * ‖v‖ := by
    have h2 := norm_add_le (w - Complex.I • v) (Complex.I • v)
    rw [sub_add_cancel, norm_smul, Complex.norm_I, one_mul] at h2
    linarith
  have h2 : τ ![v, w] = ‖v‖ ^ 2 + (inner ℂ v (w - Complex.I • v)).im := by
    have h3 : (inner ℂ v (Complex.I • v)).im = ‖v‖ ^ 2 := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    rw [hτ, ← h3, inner_sub_right, Complex.sub_im]
    ring
  have h3 : |(inner ℂ v (w - Complex.I • v)).im| ≤ ‖v‖ * (1 / 2 * ‖v‖) :=
    (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h5 := (abs_le.1 h3).1
  rw [h2]
  nlinarith [sq_nonneg ‖v‖]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]

/-- **Almost holomorphic maps to a hermitian space** with boundary outside a ball and area zero
satisfy the conditions for monotonicity, for the square of the norm. -/
theorem exists_hasPrimitiveBeyond {τ : V [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ v w : V, τ ![v, w] = (inner ℂ v w).im) {f : S → V}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f) {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hq : ∀ p, r₀ ≤ ‖f p‖ →
      ‖partialDeriv f 0 p - Complex.I • partialDeriv f 1 p‖ ≤ 1 / 2 * ‖partialDeriv f 1 p‖)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, r₁ ≤ ‖f p‖)
    (h0 : integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
      (pullback (𝓡∂ 2) 𝓘(ℝ, V) f fun _ => τ) = 0) :
    ∃ κ : S → V →L[ℝ] ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ κ ∧
      HasPrimitiveBeyond (pullback (𝓡∂ 2) 𝓘(ℝ, V) f fun _ => τ) f κ
        (fun p => ‖f p‖ ^ 2 / (2 * r₁)) 7 (r₀ ^ 2 / (2 * r₁)) (r₁ ^ 2 / (2 * r₁)) := by
  have hr₁ : 0 < 2 * r₁ := by linarith
  let T : V →L[ℝ] V →L[ℝ] ℝ := ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V)
    (F := ℝ) (0 : Fin 1)).symm : _ →L[ℝ] _).comp τ.curryLeft
  have hT : ∀ x y, T x y = τ ![x, y] := fun x y => congrArg τ (funext fun i => by
    fin_cases i <;> rfl)
  let κ : S → V →L[ℝ] ℝ := fun p => ((1 / 2 : ℝ) • T) (f p)
  have hκ : ∀ p j, partialDeriv κ j p = ((1 / 2 : ℝ) • T) (partialDeriv f j p) := fun p j =>
    DFunLike.congr_fun ((((1 / 2 : ℝ) • T).hasFDerivAt (x := f p)).hasMFDerivAt.comp p
      ((hf p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv _
  have hd : ∀ p, density (pullback (𝓡∂ 2) 𝓘(ℝ, V) f fun _ => τ) p =
      τ ![partialDeriv f 1 p, partialDeriv f 0 p] := fun p =>
    congrArg τ (funext fun i => by fin_cases i <;> rfl)
  have hswap : ∀ x y : V, τ ![x, y] = -τ ![y, x] := fun x y => by
    rw [hτ, hτ, ← inner_conj_symm, Complex.conj_im]
  refine ⟨κ, ((1 / 2 : ℝ) • T).contDiff.contMDiff.comp hf, fun p hp => ?_, fun p hp j => ?_,
    fun p q _ _ => ?_, fun p hp hp' => ?_, Or.inr ⟨fun p => ?_, fun p hp => ?_, h0⟩⟩
  · have h1 : r₀ ^ 2 < ‖f p‖ ^ 2 := (div_lt_div_iff_of_pos_right hr₁).1 hp
    rw [hd]
    exact sq_norm_add_sq_norm_le hτ (hq p (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1).le)
  · have h1 : ‖f p‖ ^ 2 < r₁ ^ 2 := (div_lt_div_iff_of_pos_right hr₁).1 hp.2
    have h2 : ‖f p‖ < r₁ := lt_of_pow_lt_pow_left₀ 2 (by linarith) h1
    let : InnerProductSpace ℝ V := .complexToReal
    have h3 : HasFDerivAt (fun x : V => ‖x‖ ^ 2 / (2 * r₁)) ((2 * r₁)⁻¹ • 2 • innerSL ℝ (f p))
        (f p) := by
      simpa only [div_eq_inv_mul] using
        ((hasStrictFDerivAt_norm_sq (f p)).hasFDerivAt.const_mul (2 * r₁)⁻¹)
    have h4 : partialDeriv (fun p => ‖f p‖ ^ 2 / (2 * r₁)) j p =
        (2 * r₁)⁻¹ * (2 * inner ℝ (f p) (partialDeriv f j p)) :=
      (DFunLike.congr_fun (h3.hasMFDerivAt.comp p
        ((hf p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv _).trans (by
          change (2 * r₁)⁻¹ * (2 • inner ℝ (f p) (partialDeriv f j p)) = _
          rw [nsmul_eq_mul, Nat.cast_ofNat])
    rw [h4, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hr₁), abs_two, inv_mul_le_iff₀ hr₁, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _))) zero_le_two
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 : (κ p - κ q) v = 1 / 2 * τ ![f p - f q, v] := by
      rw [← hT, map_sub]
      exact (mul_sub _ _ _).symm
    rw [h1, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 := abs_apply_le hτ (f p - f q) v
    nlinarith [mul_nonneg (norm_nonneg (f p - f q)) (norm_nonneg v)]
  · have h1 : ‖f p‖ ^ 2 < r₁ ^ 2 := (div_lt_div_iff_of_pos_right hr₁).1 hp'.2
    exact absurd (lt_of_pow_lt_pow_left₀ 2 (by linarith) h1) (hb p hp).not_gt
  · have h1 : ∀ x y : V, ((1 / 2 : ℝ) • T) x y = 1 / 2 * τ ![x, y] := fun x y =>
      congrArg (1 / 2 * ·) (hT x y)
    rw [hd, hκ, hκ, h1, h1, hswap (partialDeriv f 0 p)]
    ring
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (hb p hp) 2) hr₁.le

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
