import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.HigherCat.MultiplicativeZigzag
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SegalColimits

/-!
# The Segal projections of a symmetric monoidal quasicategory

A symmetric monoidal quasicategory `C` is a `Γ`-object, and `C.projMap i` is the map
`C⟨m⟩ ⟶ C⟨1⟩` that comes from the map of pointed sets that singles out the element `i`.  These maps
are the components of the left leg of the official multiplicative zigzag.

## Main result

* `Published3.Links.SegalProjection.map_fst_multiplicativeZigzag`: the left leg.
-/

open CategoryTheory Limits HigherCat.Bridge

universe u

namespace Published3.Links.SegalProjection

/-- **The Segal projections are the components of the left leg** of the multiplicative zigzag. -/
theorem map_fst_multiplicativeZigzag (C : Canon.SymmetricMonoidalQuasicategory.{u}) (m : ℕ) :
    (HigherCat.multiplicativeZigzag (toCanonGamma ⋙ C.diagram) m).map WalkingSpan.Hom.fst =
      Pi.lift fun i => C.projMap i :=
  congrArg (fun f : ∀ _ : Fin m, C.diagram.obj (Canon.SegalGamma.mk m) ⟶ C.underlying => Pi.lift f)
    (funext fun i => congrArg C.diagram.map (toCanonGamma_map_segalMorphism m i))

end Published3.Links.SegalProjection
