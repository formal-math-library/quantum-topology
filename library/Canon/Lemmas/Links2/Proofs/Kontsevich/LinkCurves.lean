import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Curves

/-!
# The curves of a link

The proof of the invariance of the Kontsevich integral speaks of families of closed curves of period
one. A family consists of the curves of a link exactly when it consists of the components of an
official `Knot.Link` in `ℝ³`, which have period `2π`.
-/

open scoped Manifold
open Real

namespace Published2.Links.Kontsevich

variable {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Every finite family of curves in `ℝ³` is the family of curves of a link exactly when it consists
of the components of an official link, run through with period one. -/
theorem isLinkCurves_iff :
    Canon.Kontsevich.IsLinkCurves γ ↔
      ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, γ = fun i s ↦ L i (2 * π * s) := by
  constructor
  · refine fun h ↦ ⟨Knot.Link.ofPeriodOne h.toLink (Equiv.refl (Fin n)), ?_⟩
    funext i s
    change γ i s = γ i ((2 * π)⁻¹ * (2 * π * s))
    rw [inv_mul_cancel_left₀ (by positivity)]
  · rintro ⟨L, rfl⟩
    exact Canon.Kontsevich.isLinkCurves_curve L.toPeriodOne

/-- The official link with given curves is unique. -/
theorem link_unique {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : (fun i s ↦ L i (2 * π * s)) = fun i s ↦ L' i (2 * π * s)) : L = L' :=
  Knot.Link.ext fun i t ↦ by
    have := congrFun (congrFun h i) ((2 * π)⁻¹ * t)
    rwa [mul_inv_cancel_left₀ (by positivity)] at this

end Published2.Links.Kontsevich
