import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.HigherCat.MultiplicativeZigzag
import Canon.Other.Proofs.HigherCategory.Quasicategory.Good

/-!
# The tensor product of a symmetric monoidal quasicategory

A symmetric monoidal quasicategory `C` is a `Γ`-object, and its tensor product is the map
`C⟨2⟩ ⟶ C⟨1⟩` that comes from the fold map of pointed sets.  This is the right leg of the official
multiplicative zigzag of the `Γ`-object in arity two.

## Main result

* `Published3.Links.TensorZigzag.map_snd_multiplicativeZigzag`: the right leg.
-/

open CategoryTheory Limits HigherCat.Bridge

universe u

namespace Published3.Links.TensorZigzag

/-- **The tensor product is the right leg of the multiplicative zigzag** in arity two. -/
theorem map_snd_multiplicativeZigzag (C : Canon.SymmetricMonoidalQuasicategory.{u}) :
    (HigherCat.multiplicativeZigzag (toCanonGamma ⋙ C.diagram) 2).map WalkingSpan.Hom.snd =
      C.tensor := by
  refine congrArg C.diagram.map (Canon.SegalGamma.Hom.ext (funext fun i => ?_))
  change finSuccEquiv 1 (if i.succ = 0 then 0 else 1) = some 0
  rw [if_neg (Fin.succ_ne_zero i)]
  exact finSuccEquiv_succ 0

end Published3.Links.TensorZigzag
