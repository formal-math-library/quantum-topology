import Canon.HigherFusion.FusionTwo.Classification.Superspace

/-!
# Powers of an involution

## Main results

* `HigherFusion.IdInvolution.pow_odd`: the element of `ℤ/2` that is not neutral acts by the
  involution.
* `HigherFusion.IdInvolution.pow_comp_pow`: the action of a product.
-/

universe u v w

open CategoryTheory

namespace HigherFusion

/-- The elements of `ℤ/2` are their own inverses. -/
theorem Parity.mul_self (z : Parity.{u}) : z * z = 1 := by
  have h : ∀ z : Multiplicative (ZMod 2), z * z = 1 := by unfold Multiplicative; decide
  exact ULift.ext _ _ (h z.down)

/-- An element of `ℤ/2` cancels itself. -/
theorem Parity.mul_mul_self (z z' : Parity.{u}) : z * (z * z') = z' := by
  rw [← mul_assoc, Parity.mul_self, one_mul]

/-- The element of `ℤ/2` that is not neutral. -/
def Parity.odd : Parity.{u} := ULift.up (Multiplicative.ofAdd 1)

namespace IdInvolution

variable {C : Type w} [Category.{v} C] (θ : IdInvolution C)

/-- The element that is not neutral acts by the involution. -/
theorem pow_odd (X : C) : θ.pow Parity.odd X = θ.app X :=
  if_neg fun h => absurd (congrArg ULift.down h) (by decide)

/-- The action of a product. -/
theorem pow_comp_pow (z z' : Parity.{max w v}) (X : C) :
    θ.pow z X ≫ θ.pow z' X = θ.pow (z * z') X := by
  rw [mul_comm, θ.pow_mul]

end IdInvolution

end HigherFusion
