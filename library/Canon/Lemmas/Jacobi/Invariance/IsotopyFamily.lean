/-
The family of curves of an isotopy of knots.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Jacobi.Invariance.Variation
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The family of curves of an isotopy

An isotopy of knots in space is a smooth family of embedded closed curves.

## Main results

* `Jacobi.Invariance.exists_curveFamily_of_isotopicB`

This file contains lemmas and auxiliary definitions only.
-/

open scoped ContDiff Manifold

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space)

/-- Isotopic knots are two curves of a smooth family of knots. -/
theorem exists_curveFamily_of_isotopicB {K₀ K₁ : Knot.Link 𝓘(ℝ, Space) Space 1}
    (h : K₀.IsotopicB K₁) :
    ∃ (Γ : CurveFamily) (K : ℝ → Knot.Link 𝓘(ℝ, Space) Space 1),
      (∀ u, Γ.curve u = K u 0) ∧ K 0 = K₀ ∧ K 1 = K₁ := by
  obtain ⟨K, hK, h₀, h₁⟩ := h
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 0 p.2 := by
    have h := hK 0
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  refine ⟨⟨fun u => K u 0, hs, fun u => (K u).periodic' 0, fun u θ hd => ?_,
    fun u θ θ' e => ((K u).injective' 0 0 θ θ' e).2⟩, K, fun _ => rfl, h₀, h₁⟩
  refine (K u).mfderiv_ne_zero' 0 θ ?_
  rw [mfderiv_eq_fderiv]
  refine ContinuousLinearMap.ext_ring ?_
  exact fderiv_apply_one_eq_deriv.trans hd

end Jacobi.Invariance
