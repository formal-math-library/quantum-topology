/-
Links of circles in space given by curves of period one, and their reorientations.
-/
import Canon.Lemmas.Links2.Proofs.Knot.ProperLinkLinking

/-!
# Links of circles in space

The proofs on pure braids build a link in `ℝ³` from curves of period one (`ofCurves`) and run its
second circle backwards (`reversed`). Up to the change of parameter the first is an official link
and every official link arises in this way; the second is an official reorientation.

## Main results

* `Published2.Links.PureBraidClosure.linkEquiv_ofCurves`, `exists_linkEquiv_ofCurves`: the curves
  are official links, and all of them.
* `Published2.Links.PureBraidClosure.linkEquiv_reversed`: the reversed link is reoriented.
-/

noncomputable section

open scoped Manifold ContDiff
open Real

namespace Published2.Links.PureBraidClosure

open Canon.PureBraidClosure ProperLinkLinking

variable {n : ℕ}

/-- The official link of a link given by curves of period one consists of these curves, run with
period `2π`. -/
theorem linkEquiv_ofCurves {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ∀ p, ContDiff ℝ ∞ (γ p)) (h₂ : ∀ p, Function.Periodic (γ p) 1)
    (h₃ : ∀ p t, deriv (γ p) t ≠ 0)
    (h₄ : ∀ p q s t, γ p s = γ q t → p = q ∧ ∃ j : ℤ, t = s + j) (i : Fin n) (t : ℝ) :
    linkEquiv (ofCurves γ h₁ h₂ h₃ h₄) i (2 * π * t) = γ i t :=
  congrArg (γ i) (inv_mul_cancel_left₀ (by positivity) t)

/-- Every official link is given by curves of period one. -/
theorem exists_linkEquiv_ofCurves (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (h₁ : ∀ p, ContDiff ℝ ∞ (γ p))
      (h₂ : ∀ p, Function.Periodic (γ p) 1) (h₃ : ∀ p t, deriv (γ p) t ≠ 0)
      (h₄ : ∀ p q s t, γ p s = γ q t → p = q ∧ ∃ j : ℤ, t = s + j),
      linkEquiv (ofCurves γ h₁ h₂ h₃ h₄) = L := by
  let P := linkEquiv.symm L
  refine ⟨P.circle, contDiff_circle P, P.isProperLinkFamily.circle_periodic, fun p t h =>
    P.isProperLinkFamily.circle_velocity p t ((Canon.curveVelocity_eq_deriv _ _).trans h),
    P.isProperLinkFamily.circle_injective, Knot.Link.ext fun i t => ?_⟩
  exact congrArg (L i) (mul_inv_cancel_left₀ (by positivity) t)

/-- **The second circle run backwards.** The reversed link is the official link with its second
component reoriented. -/
theorem linkEquiv_reversed (L : Canon.ProperLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 0) :
    linkEquiv (reversed L) = (linkEquiv L).reorient ![false, true] := by
  refine Knot.Link.ext fun i t => ?_
  fin_cases i
  · rfl
  · exact congrArg (L.circle 1) (mul_neg _ _).symm

end Published2.Links.PureBraidClosure

end
