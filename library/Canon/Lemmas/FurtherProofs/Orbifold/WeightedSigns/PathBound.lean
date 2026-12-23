import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PathBound
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# A lower bound for evolution operators with a bounded symmetric term

Let `D` be a symmetric operator on an inner product space and `B` a bounded symmetric operator on
its completion, which need not act on the space itself.  A lower bound for `D + B` is one for
`d/dt + D + B` on paths with compact support.

## Main results

* `FurtherProofs.Orbifold.mul_integral_norm_sq_le_of_symmetric`
-/

open scoped RealInnerProductSpace Topology
open Filter UniformSpace Module MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {D : End ℝ S}
  {B : Completion S →L[ℝ] Completion S}

/-- **The lower bound** for `d/dt + D + B` on paths with compact support. -/
theorem mul_integral_norm_sq_le_of_symmetric (hD : D.IsSymmetric) (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ v : S, c * ‖v‖ ≤ ‖(D v : Completion S) + B v‖) {u u' : ℝ → S}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : Continuous u') (hDu : Continuous fun t => D (u t))
    (hs : HasCompactSupport u) : c ^ 2 * ∫ t, ‖u t‖ ^ 2 ≤
      ∫ t, ‖((u' t + D (u t) : S) : Completion S) + B (u t)‖ ^ 2 := by
  let ι : S →L[ℝ] Completion S := Completion.toComplL
  let G (t : ℝ) : Completion S := ι (D (u t)) + B (ι (u t))
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hsu' : HasCompactSupport u' := (funext fun t => (hu t).deriv : deriv u = u') ▸ hs.deriv
  have hG : Continuous G := (ι.continuous.comp hDu).add (B.continuous.comp (ι.continuous.comp hcu))
  have hd (t : ℝ) : HasDerivAt (fun t => ⟪ι (u t), G t⟫) (2 * ⟪ι (u' t), G t⟫) t := by
    have h₁ := InstantonKnot.hasDerivAt_inner_symmetric hD (hu t) hDu.continuousAt
    have h₂ := ι.hasFDerivAt.comp_hasDerivAt t (hu t)
    have h₃ := h₁.add (h₂.inner ℝ (B.hasFDerivAt.comp_hasDerivAt t h₂))
    have h₄ : ⟪ι (u t), B (ι (u' t))⟫ = ⟪ι (u' t), B (ι (u t))⟫ := by
      rw [← hB, real_inner_comm]
    have h₅ (v w : S) : ⟪v, w⟫ = ⟪ι v, ι w⟫ := (Completion.inner_coe v w).symm
    refine (h₃.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · change _ + (⟪ι (u t), B (ι (u' t))⟫ + ⟪ι (u' t), B (ι (u t))⟫) =
        2 * ⟪ι (u' t), ι (D (u t)) + B (ι (u t))⟫
      rw [h₄, h₅, inner_add_right]
      ring
    · change ⟪ι (u t), ι (D (u t)) + B (ι (u t))⟫ = ⟪u t, D (u t)⟫ + ⟪ι (u t), B (ι (u t))⟫
      rw [inner_add_right, ← h₅]
  have hi {v w : ℝ → Completion S} (hv : Continuous v) (hw : Continuous w)
      (hvs : HasCompactSupport v) : Integrable fun t => ⟪v t, w t⟫ :=
    (hv.inner hw).integrable_of_hasCompactSupport <| hvs.mono <|
      Function.support_subset_iff'.2 fun t ht => by
        rw [Function.notMem_support.1 ht, inner_zero_left]
  have hι {v : ℝ → S} (hv : HasCompactSupport v) : HasCompactSupport fun t => ι (v t) :=
    hv.comp_left (map_zero ι)
  have hιu : Continuous fun t => ι (u t) := ι.continuous.comp hcu
  have hιu' : Continuous fun t => ι (u' t) := ι.continuous.comp hu'
  have h₃ : Integrable fun t => 2 * ⟪ι (u' t), G t⟫ := (hi hιu' hG (hι hsu')).const_mul 2
  have h₁ : ∫ t, 2 * ⟪ι (u' t), G t⟫ = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hd h₃ (hi hιu hG (hι hs))
  have h₂ : Integrable fun t => c ^ 2 * ‖u t‖ ^ 2 := by
    refine ((hi hιu hιu (hι hs)).congr (.of_forall fun t => ?_)).const_mul _
    exact (real_inner_self_eq_norm_sq _).trans (congrArg (· ^ 2) (Completion.norm_coe _))
  have h₄ : c ^ 2 * ∫ t, ‖u t‖ ^ 2 = ∫ t, (c ^ 2 * ‖u t‖ ^ 2 + 2 * ⟪ι (u' t), G t⟫) := by
    rw [integral_add h₂ h₃, h₁, add_zero, integral_const_mul]
  have h₅ (t : ℝ) : ((u' t + D (u t) : S) : Completion S) + B (u t) = ι (u' t) + G t :=
    (congrArg (· + _) (Completion.coe_add _ _)).trans (add_assoc _ _ _)
  rw [h₄]
  refine integral_mono (h₂.add h₃) ?_ fun t => ?_
  · have h₆ : Continuous fun t => ι (u' t) + G t := hιu'.add hG
    have h₇ : HasCompactSupport fun t => ι (u' t) + G t := (hι hsu').add
      ((hι (hs.comp_left (map_zero D))).add ((hι hs).comp_left (map_zero B)))
    refine (hi h₆ h₆ h₇).congr (.of_forall fun t => ?_)
    exact (real_inner_self_eq_norm_sq _).trans (congrArg (‖·‖ ^ 2) (h₅ t).symm)
  · dsimp only
    rw [h₅, norm_add_sq_real]
    have h₆ := pow_le_pow_left₀ (by positivity) (h (u t)) 2
    rw [mul_pow] at h₆
    have h₇ : ‖(D (u t) : Completion S) + B (u t)‖ = ‖G t‖ := rfl
    rw [h₇] at h₆
    nlinarith [sq_nonneg ‖ι (u' t)‖]

end FurtherProofs.Orbifold
