/-
The coproduct, counit and antipode of the small quantum group of `sl₂` are the official ones.
-/
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Bridge

/-!
# The Hopf algebra structure of the small quantum group `u_ζ(sl₂)`

`UqSl2.SmallU ζ ℓ` is the quotient of `U_ζ(sl₂)` by `E ^ ℓ`, `F ^ ℓ` and `K ^ ℓ - 1`, with a
coproduct, a counit and an antipode induced from `U_ζ(sl₂)`.  For a primitive root of unity `ζ` of
odd order `ℓ` the isomorphism `QuantumGroup.SmallSlTwo.equivQuotient`, which matches the generators,
takes the official ones to these.

## Main statements

* `Published2.Links.QuantumGroup.smallComul_equivQuotient`
* `Published2.Links.QuantumGroup.smallCounit_equivQuotient`
* `Published2.Links.QuantumGroup.smallAntipode_equivQuotient`
* `Published2.Links.QuantumGroup.smallAntipodeAlgHom_equivQuotient`
-/

noncomputable section

universe u

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup
open UqSl2 (gen toSmall)

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ) [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)]

attribute [local instance] SmallSlTwo.isSmallRoot

/-- **Coproducts agree**: the coproduct `UqSl2.smallComul` is the one of the official Hopf algebra
`QuantumGroup.SmallSlTwo ζ ℓ`. -/
theorem smallComul_equivQuotient (x : SmallSlTwo ζ ℓ) :
    UqSl2.smallComul ζ ℓ (SmallSlTwo.equivQuotient ζ ℓ x) =
      TensorProduct.map (SmallSlTwo.equivQuotient ζ ℓ : SmallSlTwo ζ ℓ →ₗ[k] UqSl2.SmallU ζ ℓ)
        (SmallSlTwo.equivQuotient ζ ℓ : SmallSlTwo ζ ℓ →ₗ[k] UqSl2.SmallU ζ ℓ)
        (Coalgebra.comul x) :=
  (CoalgHomClass.map_comp_comul_apply (SmallSlTwo.equivQuotient ζ ℓ) x).symm

/-- **Counits agree**: the counit `UqSl2.smallCounit` is the one of the official Hopf algebra
`QuantumGroup.SmallSlTwo ζ ℓ`. -/
theorem smallCounit_equivQuotient (x : SmallSlTwo ζ ℓ) :
    UqSl2.smallCounit ζ ℓ (SmallSlTwo.equivQuotient ζ ℓ x) = Coalgebra.counit (R := k) x :=
  CoalgHomClass.counit_comp_apply (SmallSlTwo.equivQuotient ζ ℓ) x

/-- **Antipodes agree**, as homomorphisms into the opposite algebra: `UqSl2.smallAntipodeAlgHom` is
the antipode of the official Hopf algebra `QuantumGroup.SmallSlTwo ζ ℓ`. -/
theorem smallAntipodeAlgHom_equivQuotient (x : SmallSlTwo ζ ℓ) :
    UqSl2.smallAntipodeAlgHom ζ ℓ (SmallSlTwo.equivQuotient ζ ℓ x) =
      MulOpposite.op (SmallSlTwo.equivQuotient ζ ℓ (HopfAlgebra.antipode k x)) := by
  let e : SmallSlTwo ζ ℓ →ₐ[k] UqSl2.SmallU ζ ℓ := SmallSlTwo.algEquivQuotient ζ ℓ
  have h (g : UqSl2.Gen) : UqSl2.smallAntipodeAlgHom ζ ℓ (toSmall ζ ℓ (gen g)) =
      MulOpposite.op (toSmall ζ ℓ (UqSl2.antipodeGen ζ g).unop) :=
    congrArg MulOpposite.op (UqSl2.Small.antipode_toSmall_gen g)
  refine DFunLike.congr_fun (f := (UqSl2.smallAntipodeAlgHom ζ ℓ).comp e)
    (g := (AlgHom.op e).comp (SmallSlTwo.antipodeAlgHom ζ ℓ))
    (SmallSlTwo.algHom_ext ζ ℓ ?_ ?_ ?_) x
  · simp [e, h, SmallSlTwo.antipodeAlgHom, UqSl2.antipodeGen, SmallSlTwo.toSmall_Kinv]
  · simp [e, h, SmallSlTwo.antipodeAlgHom, UqSl2.antipodeGen]
  · simp [e, h, SmallSlTwo.antipodeAlgHom, UqSl2.antipodeGen, SmallSlTwo.toSmall_Kinv]

/-- **Antipodes agree**, as linear maps: `UqSl2.smallAntipode` is the antipode of the official Hopf
algebra `QuantumGroup.SmallSlTwo ζ ℓ`. -/
theorem smallAntipode_equivQuotient (x : SmallSlTwo ζ ℓ) :
    UqSl2.smallAntipode ζ ℓ (SmallSlTwo.equivQuotient ζ ℓ x) =
      SmallSlTwo.equivQuotient ζ ℓ (HopfAlgebra.antipode k x) :=
  congrArg MulOpposite.unop (smallAntipodeAlgHom_equivQuotient ζ ℓ x)

end Published2.Links.QuantumGroup
