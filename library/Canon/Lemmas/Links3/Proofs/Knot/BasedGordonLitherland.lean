import Canon.Lemmas.GordonLitherland.BasedForm

/-!
# The Gordon–Litherland form at a base point

On a connected spanning surface a form on the abelianised fundamental group at a base point has the
transfer linking numbers of loops as values exactly when it is the Gordon–Litherland form, carried
over by the Hurewicz isomorphism.

## Main results

* `Published3.Links.isBasedForm_iff`: the two forms agree along the Hurewicz isomorphism.
-/

open scoped Manifold

noncomputable section

namespace Published3.Links

open Knot Knot.GordonLitherland

variable {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- On a connected spanning surface, a form on the abelianised fundamental group at a base point is
the form of the transfer linking numbers of loops exactly when the Hurewicz isomorphism carries it
to the Gordon–Litherland form on the first homology. -/
theorem isBasedForm_iff {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : L.IsSpanningSurface F) [PathConnectedSpace F] (x₀ : F)
    (G : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup F x₀)))) :
    IsBasedForm F x₀ G ↔ IsGordonLitherlandForm F
      (G.comp (baseEquiv x₀).symm.toLinearMap (baseEquiv x₀).symm.toLinearMap) := by
  rw [isGordonLitherlandForm_iff hF x₀]
  refine iff_of_eq (congrArg _ (LinearMap.ext₂ fun x y => ?_))
  simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

end Published3.Links
