/-
Tangent vectors of a group as points over the dual numbers.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.FrameTwist
import Canon.RingTheory.HopfAlgebra.PointDerivation

/-!
# The point over the dual numbers of a tangent vector

## Main definitions

* `HopfAlgebra.PointDerivation.dualPoint`: the point `1 + ε ξ` of a point derivation `ξ`.
-/

noncomputable section

open Coalgebra HopfAlgebra
open ClassicalLanglands.BunG (pointAlgHom)

universe u

variable {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L]

/-- The point `1 + ε ξ` of a group over the dual numbers. -/
def HopfAlgebra.PointDerivation.dualPoint (ξ : PointDerivation k L) : L →ₐ[k] TrivSqZeroExt k k :=
  pointAlgHom (Bialgebra.counitAlgHom k L) (PointDerivation.toForm k L ξ) fun x y ↦
    (PointDerivation.toForm_mul ξ x y).trans
      (congrArg (counit (R := k) x * PointDerivation.toForm k L ξ y + ·) (mul_comm _ _))

/-- The components of `1 + ε ξ`. -/
theorem HopfAlgebra.PointDerivation.dualPoint_apply (ξ : PointDerivation k L) (f : L) :
    ξ.dualPoint f = TrivSqZeroExt.inl (counit f) +
      TrivSqZeroExt.inr (PointDerivation.toForm k L ξ f) :=
  rfl
