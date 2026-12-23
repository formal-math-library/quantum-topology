/-
The co-opposite of a finite-dimensional Hopf algebra over a field: the same algebra with the
coproduct reversed, the same counit and the inverse of the antipode.
-/
import Canon.Hopf.DrinfeldDoubleAlgebra
import Canon.Lemmas.Hopf.DoubleHopf

/-!
# The co-opposite Hopf algebra

Let `A` be a bialgebra over a commutative semiring `R`. The algebra `A` with the coproduct
`a ↦ ∑ a₂ ⊗ a₁` for `Δ a = ∑ a₁ ⊗ a₂`, and the counit of `A`, is again a bialgebra. When `A` is
a finite-dimensional Hopf algebra over a field, it is a Hopf algebra, and its antipode is the
inverse `S⁻¹` of the antipode of `A`.

## Main definitions

* `Hopf.Cop R A`: a copy of the type `A` that carries this structure.

## Main results

* `Hopf.Cop.comul_def`, `Hopf.Cop.counit_def`, `Hopf.Cop.antipode_def`: the structure maps of
  `Hopf.Cop R A` in terms of those of `A`.

## Implementation notes

`Hopf.Cop R A` is a plain definition and unfolds to `A`: an element of `A` is an element of
`Hopf.Cop R A`, and the two have the same product. The lemmas named `_def` hold by unfolding;
in them, the right-hand side is an expression in the Hopf algebra `A`.
-/

open Coalgebra HopfAlgebra TensorProduct

noncomputable section

namespace Hopf

/-- The co-opposite of `A`: a copy of the type `A`. When `A` is a bialgebra over `R` it carries
the product, the unit and the counit of `A`, and the reversed coproduct. -/
def Cop (_R A : Type*) : Type _ := A

namespace Cop

variable {R A : Type*}

instance instRing [Ring A] : Ring (Cop R A) :=
  inferInstanceAs (Ring A)

variable [CommSemiring R] [Ring A]

instance instAlgebra [Algebra R A] : Algebra R (Cop R A) :=
  inferInstanceAs (Algebra R A)

section Bialgebra

variable [Bialgebra R A]

instance instCoalgebra : Coalgebra R (Cop R A) :=
  copCoalgebra R A

/-- The coproduct of `Hopf.Cop R A` is the coproduct of `A` with its two legs exchanged. -/
theorem comul_def (a : Cop R A) :
    comul (R := R) a = TensorProduct.comm R A A (comul (R := R) (A := A) a) :=
  rfl

/-- The counit of `Hopf.Cop R A` is the counit of `A`. -/
theorem counit_def (a : Cop R A) : counit (R := R) a = counit (R := R) (A := A) a :=
  rfl

instance instBialgebra : Bialgebra R (Cop R A) :=
  Bialgebra.mk' R (Cop R A) (Bialgebra.counit_one (R := R) (A := A))
    (fun {a b} => Bialgebra.counit_mul (R := R) (A := A) a b)
    (congrArg (TensorProduct.comm R A A) (Bialgebra.comul_one (R := R) (A := A)))
    (fun {a b} => (congrArg (TensorProduct.comm R A A)
      (Bialgebra.comul_mul (R := R) (A := A) a b)).trans
        (map_mul (Algebra.TensorProduct.comm R A A) _ _))

end Bialgebra

end Cop

namespace Cop

variable (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

instance instHopfAlgebra : HopfAlgebra k (Cop k A) where
  antipode := DrinfeldDouble.antipodeInv k A
  mul_antipode_rTensor_comul := LinearMap.ext fun a : A => by
    have h := sum_antipodeInv_mul (DrinfeldDouble.antipodeInv_antipode k A)
      (DrinfeldDouble.antipode_antipodeInv k A) (ℛ k a).index (ℛ k a).left (ℛ k a).right
      (ℛ k a).eq
    change LinearMap.mul' k A ((DrinfeldDouble.antipodeInv k A).rTensor A
      (TensorProduct.comm k A A (comul (R := k) (A := A) a))) =
        algebraMap k A (counit (R := k) (A := A) a)
    rw [← (ℛ k a).eq, ← h]
    simp
  mul_antipode_lTensor_comul := LinearMap.ext fun a : A => by
    have h := sum_mul_antipodeInv (DrinfeldDouble.antipodeInv_antipode k A)
      (DrinfeldDouble.antipode_antipodeInv k A) (ℛ k a).index (ℛ k a).left (ℛ k a).right
      (ℛ k a).eq
    change LinearMap.mul' k A ((DrinfeldDouble.antipodeInv k A).lTensor A
      (TensorProduct.comm k A A (comul (R := k) (A := A) a))) =
        algebraMap k A (counit (R := k) (A := A) a)
    rw [← (ℛ k a).eq, ← h]
    simp

/-- The antipode of `Hopf.Cop k A` is the inverse of the antipode of `A`. -/
theorem antipode_def (a : Cop k A) :
    antipode k a = DrinfeldDouble.antipodeInv k A a :=
  rfl

end Cop

end Hopf
