import Canon.Lemmas.Links2.Proofs.TQFT.LinkedBordismTest
import Canon.Lemmas.Links2.UniversalConstruction.Basic
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Vectors
import Canon.Published2.UniversalConstruction.Unit

/-!
# The space of the empty surface

A multiplicative invariant of closed linked bordisms that takes the value one makes the space of the
empty surface a line.  The proofs and the universal construction identify that space with the
scalars in the same way.

## Main result

* `Published2.Links.LinkedBordismUnit.unitEquiv_spaceEquiv`
-/

namespace Published2.Links.LinkedBordismUnit

open Canon LinkedBordismMap

variable {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  (hmul : ∀ W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
    θ (W.comp V) = θ W * θ V)
  {E : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty} (hE : θ E = 1)

/-- **The space of the empty surface** is identified with the scalars as in the universal
construction, for every multiplicative invariant `θ` with the value one. -/
theorem unitEquiv_spaceEquiv (v : bhmvSpace θ ExtendedSurface.empty) :
    UniversalConstruction.unitEquiv (z := fun x y => closedPairing θ ExtendedSurface.empty y x)
      θ hmul ⟨E, hE⟩ (UniversalSpace.spaceEquiv (closedPairing θ ExtendedSurface.empty) v) =
      bhmvSpace.unitEquiv hmul hE v := by
  refine LinearMap.congr_fun (bhmvSpace.hom_ext
    (f := (UniversalConstruction.unitEquiv θ hmul ⟨E, hE⟩).toLinearMap ∘ₗ
      (UniversalSpace.spaceEquiv (closedPairing θ ExtendedSurface.empty)).toLinearMap)
    (g := (bhmvSpace.unitEquiv hmul hE).toLinearMap) fun x => ?_) v
  refine Eq.trans ?_ (bhmvSpace.unitEquiv_vector hmul hE x).symm
  exact (Finsupp.linearCombination_single ℂ 1 x).trans (one_mul _)

end Published2.Links.LinkedBordismUnit
