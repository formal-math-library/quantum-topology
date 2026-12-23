import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Other.Proofs.Lemmas.FiniteType.LinkLinking

/-!
# The linking number of a two-component link of circles

The proofs on pure braids see a link of circles in `ℝ³` as a proper link without arcs, with circles
of period one, and take the integral of Gauss as the linking number of two circles.  Proper links
without arcs are the official links, with circles of period `2π`, and the two linking numbers agree.

## Main results

* `Published2.Links.ProperLinkLinking.linkEquiv`: proper links without arcs are official links.
* `Published2.Links.ProperLinkLinking.linking_eq_linkingNumber`: the linking numbers agree.
-/

noncomputable section

open scoped Manifold ContDiff
open Real

namespace Published2.Links.ProperLinkLinking

open Canon.PureBraidClosure

variable {n : ℕ}

/-- A proper link of space without arcs is an official link: the circle `i` of the official link is
`t ↦ L.circle i (t / 2π)`. -/
def linkEquiv : Canon.ProperLink (𝓡 3) Space n 0 ≃ Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n where
  toFun L := .ofContDiff (fun i t => L.circle i ((2 * π)⁻¹ * t))
    (fun i => (contDiff_circle L i).comp (contDiff_const.mul contDiff_id))
    (fun i t => by
      simp only [mul_add]
      rw [inv_mul_cancel₀ (by positivity : (2 * π) ≠ 0)]
      exact L.isProperLinkFamily.circle_periodic i _)
    (fun i t => by
      rw [Knot.Link.deriv_curve_comp_const_mul]
      exact smul_ne_zero (by positivity) fun h => L.isProperLinkFamily.circle_velocity i _
        ((Canon.curveVelocity_eq_deriv _ _).trans h))
    fun i j s t h => by
      obtain ⟨hij, k, hk⟩ := L.isProperLinkFamily.circle_injective _ _ _ _ h
      refine ⟨hij, -k, ?_⟩
      field_simp at hk
      push_cast
      linear_combination -hk
  invFun K := ofCurves (fun i t => K i (2 * π * t))
    (fun i => (K.contDiff i).comp (contDiff_const.mul contDiff_id))
    (fun i t => by
      simp only [mul_add, mul_one]
      exact K.periodic i _)
    (fun i t => by
      rw [Knot.Link.deriv_curve_comp_const_mul]
      exact smul_ne_zero (by positivity) (K.deriv_ne_zero i _))
    fun i j s t h => by
      obtain ⟨hij, k, hk⟩ := K.injective h
      refine ⟨hij, -k, ?_⟩
      have hp : (2 * π) ≠ 0 := by positivity
      apply mul_left_cancel₀ hp
      push_cast
      linear_combination -hk
  left_inv L := by
    have hp : (2 * π) ≠ 0 := by positivity
    obtain ⟨γ, δ, h⟩ := L
    have hγ : (fun i t => γ i ((2 * π)⁻¹ * (2 * π * t))) = γ := by
      simp only [inv_mul_cancel_left₀ hp]
    refine (Canon.ProperLink.mk.injEq ..).mpr ⟨hγ, Subsingleton.elim _ _⟩
  right_inv K := Knot.Link.ext fun i t => by
    have hp : (2 * π) ≠ 0 := by positivity
    exact congrArg (K i) (mul_inv_cancel_left₀ hp t)

/-- The circles of the official link. -/
theorem linkEquiv_apply (L : Canon.ProperLink (𝓡 3) Space n 0) (i : Fin n) (t : ℝ) :
    linkEquiv L i t = L.circle i ((2 * π)⁻¹ * t) := rfl

/-- For every link of two circles in `ℝ³`, the linking number of the proofs is the official linking
number of the two components. -/
theorem linking_eq_linkingNumber (L : Canon.ProperLink (𝓡 3) Space 2 0) :
    linking L = (linkEquiv L).linkingNumber 0 1 := by
  have h := areDisjointLoops_circle L
  rw [linking, ← Canon.linkingNumber_cast h, Knot.linkingNumber_eq_curveLinkingNumber h,
    Knot.Link.linkingNumber, if_neg zero_ne_one]
  rfl

end Published2.Links.ProperLinkLinking
