import Canon.Lemmas.Links2.Proofs.Skein.ModularAction
import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundTwistValue
import Mathlib.NumberTheory.Modular

/-!
# The shears of the skein algebra of the torus

In the proofs the skein algebra of the torus is sheared along the longitude.  The `k`-fold shear is
the action of the `k`-th power of the matrix `T` with rows `(1, 1)` and `(0, 1)`.

## Main result

* `Published2.Links.TorusSkein.torusSkeinEquiv_shear`
-/

open scoped MatrixGroups

namespace Published2.Links.TorusSkein

open GluingEpimorphism

/-- **The shears of the torus**: the `k`-fold shear of the proofs is the official action of the
matrix `T ^ k`, for every integer `k`. -/
theorem torusSkeinEquiv_shear {K : Type*} [Field K] (B : Kˣ) (k : ℤ)
    (x : Canon.SkeinAlgebra Canon.Skein.Torus.orientation K B) :
    torusSkeinEquiv K B (Canon.RoundTube.shear B k x) =
      TorusSkein.modularAction K B (ModularGroup.T ^ k) (torusSkeinEquiv K B x) := by
  have h : (1 : ℤ) * 1 - k * 0 = 1 := by norm_num
  refine (torusSkeinEquiv_skeinLinearMap B h x).trans
    (congrArg (fun M => TorusSkein.modularAction K B M (torusSkeinEquiv K B x)) ?_)
  exact Subtype.ext (ModularGroup.coe_T_zpow k).symm

end Published2.Links.TorusSkein
