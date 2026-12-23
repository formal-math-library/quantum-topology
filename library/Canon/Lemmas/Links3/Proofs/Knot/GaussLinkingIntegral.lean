import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Published3.Knot.GaussLinkingIntegral

/-!
# The linking integral of Gauss

Two definitions of the linking integral of two closed curves of period one have the same integrand
and integrate over the two parameters in different orders. So the two values agree for disjoint
closed curves, and for all curves after the two curves are exchanged in one of them.

## Main results

* `Published3.Links.gaussLinkingIntegral_swap`: for all curves.
* `Published3.Links.gaussLinkingIntegral_eq`: for disjoint closed curves.
-/

namespace Published3.Links

/-- The official linking integral of two curves is the linking integral of the exchanged curves in
the sense of the proofs. Nothing is assumed of the curves. -/
theorem gaussLinkingIntegral_swap (γ δ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Canon.gaussLinkingIntegral δ γ = gaussLinkingIntegral γ δ := by
  have h (s t : ℝ) : (Matrix.of ![(deriv δ t).ofLp, (deriv γ s).ofLp, (δ t - γ s).ofLp]).det /
      ‖δ t - γ s‖ ^ 3 = gaussLinkingDensity γ δ s t := by
    rw [gaussLinkingDensity, norm_sub_rev]
    congr 1
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
    ring
  simp only [Canon.gaussLinkingIntegral, gaussLinkingIntegral, div_eq_inv_mul _ (4 * Real.pi), h]

/-- **The linking integrals of Gauss agree** for disjoint closed curves. -/
theorem gaussLinkingIntegral_eq {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : Canon.AreDisjointLoops γ δ) :
    Canon.gaussLinkingIntegral γ δ = gaussLinkingIntegral γ δ :=
  (Canon.gaussLinkingIntegral_comm h).symm.trans (gaussLinkingIntegral_swap γ δ)

end Published3.Links
