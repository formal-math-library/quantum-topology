/-
Changes of parameter of the circle that begin with the identity.
-/
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Knot.Cobordism.FamilyInverse

/-!
# Sliding along the circle

A change of parameter of the circle is the end of a smooth family of changes of parameter that
begins with the identity.

## Main definitions

* `FurtherTheorems.TangleCobordism.slide ψ t`: the change of parameter at the time `t`.
-/

open Diagram
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

variable {ψ : ℝ → ℝ}

/-- A family of changes of parameter that leads from the identity to `ψ`. -/
noncomputable def slide (ψ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (1 - Real.smoothTransition t) * s + Real.smoothTransition t * ψ s

@[simp] theorem slide_zero (ψ : ℝ → ℝ) (s : ℝ) : slide ψ 0 s = s := by
  simp [slide, Real.smoothTransition.zero]

@[simp] theorem slide_one (ψ : ℝ → ℝ) (s : ℝ) : slide ψ 1 s = ψ s := by
  simp [slide, Real.smoothTransition.one]

/-- The family is smooth. -/
theorem contDiff_slide (h : IsCircleReparam ψ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => slide ψ p.1 p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub hs).mul contDiff_snd).add (hs.mul (h.1.comp contDiff_snd))

/-- The family consists of changes of parameter. -/
theorem isCircleReparam_slide (h : IsCircleReparam ψ) (t : ℝ) : IsCircleReparam (slide ψ t) := by
  refine ⟨(contDiff_slide h).comp (contDiff_const.prodMk contDiff_id), fun s => ?_, fun s => ?_⟩
  · rw [slide, slide, h.2.1]
    ring
  · have hd : HasDerivAt (slide ψ t) ((1 - Real.smoothTransition t) * 1 +
        Real.smoothTransition t * deriv ψ s) s :=
      ((hasDerivAt_id s).const_mul _).add
        ((h.1.differentiable (by simp) s).hasDerivAt.const_mul _)
    rw [hd.deriv]
    have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    have hp := h.2.2 s
    rcases h1.lt_or_eq with h2 | h2
    · have := mul_nonneg h0 hp.le
      linarith
    · rw [h2]
      linarith

/-- A change of parameter as a diffeomorphism of the line. -/
noncomputable def reparamDiffeo (h : IsCircleReparam ψ) : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toFun := ψ
  invFun := Function.invFun ψ
  left_inv := Function.leftInverse_invFun h.strictMono.injective
  right_inv := h.apply_invFun
  contMDiff_toFun := h.1.contMDiff
  contMDiff_invFun := h.invFun.1.contMDiff

/-- The parameter that comes to a given place moves continuously. -/
theorem continuous_invFun_slide (h : IsCircleReparam ψ) (a : ℝ) :
    Continuous fun t => Function.invFun (slide ψ t) a :=
  (Knot.contDiff_symm_family (fun t => reparamDiffeo (isCircleReparam_slide h t))
    (contDiff_slide h)).continuous.comp (continuous_id.prodMk continuous_const)

end FurtherTheorems.TangleCobordism
