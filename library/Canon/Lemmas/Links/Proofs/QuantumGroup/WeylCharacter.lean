import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Other.Proofs.QuantumGroup.WeylCharacter
import Canon.RootSystem.Alcove

/-!
# Alternating sums and Weyl characters of the two kinds of Cartan datum

The library has two structures of Cartan data, `QuantumGroup.CartanDatum` and `Canon.CartanDatum`,
with the same fields; `QuantumGroup.CartanDatum.toOther` is a bijection between them
(`SharedLemmasB.toOther_bijective`). For each of them it defines the Weyl group of the weight lattice,
the alternating sums over it, and the characters given by Weyl's formula. Here these are identified.

## Main results

* `Published.Links.WeylCharacter.weylGroup_toOther`: the Weyl groups are the same group of
  automorphisms of the weight lattice.
* `Published.Links.WeylCharacter.alternatingSum_toOther`: the alternating sums agree.
* `Published.Links.WeylCharacter.isWeylCharacter_toOther_iff`: the solutions of Weyl's formula for
  a dominant weight of a datum of finite type are the one Weyl character.
-/

namespace Published.Links.WeylCharacter

open QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The simple reflections of the weight lattice agree. -/
theorem reflection_toOther_apply (i : I) (x : I → ℤ) :
    C.toOther.weightLattice.reflection i x = C.simpleReflection i x :=
  rfl

/-- The Weyl group `Canon.RootDatum.weylGroup` of the weight lattice is the Weyl group
`QuantumGroup.CartanDatum.weylGroup`. -/
theorem weylGroup_toOther : C.toOther.weightLattice.weylGroup = C.weylGroup := by
  refine congrArg Subgroup.closure (Set.ext fun s => exists_congr fun i => ?_)
  exact ⟨fun h x => h ▸ reflection_toOther_apply C i x,
    fun h => LinearEquiv.ext fun x => (h x).symm⟩

/-- The alternating sum `Canon.CartanDatum.alternatingSum` over the Weyl group is the Weyl
alternant `QuantumGroup.CartanDatum.weylAlternant`, for every weight. -/
theorem alternatingSum_toOther (x : I → ℤ) : C.toOther.alternatingSum x = C.weylAlternant x := by
  rw [Canon.CartanDatum.alternatingSum, weylGroup_toOther, CartanDatum.weylAlternant]

variable [Fintype I]

/-- A datum is of finite type in the one sense exactly when it is in the other. -/
theorem isFiniteType_toOther_iff : C.toOther.IsFiniteType ↔ C.IsFiniteType := by
  refine ⟨fun h β hβ => ?_, C.isFiniteType_toOther⟩
  have h1 := h.2 (Finsupp.equivFunOnFinite.symm β) fun h0 =>
    hβ (funext fun i => DFunLike.congr_fun h0 i)
  rwa [C.form_toOther_self] at h1

/-- `Canon.CartanDatum.IsWeylCharacter` singles out the Weyl character
`QuantumGroup.CartanDatum.weylCharacter`: an element `χ` of the group ring of the weight lattice
satisfies it for the weight `l` exactly when the datum is of finite type, `l` is dominant and `χ` is
the Weyl character of highest weight `l`. -/
theorem isWeylCharacter_toOther_iff (l : I → ℤ) (χ : AddMonoidAlgebra ℤ (I → ℤ)) :
    C.toOther.IsWeylCharacter l χ ↔
      C.IsFiniteType ∧ C.IsDominant l ∧ χ = C.weylCharacter l := by
  rw [Canon.CartanDatum.IsWeylCharacter, isFiniteType_toOther_iff]
  refine and_congr_right fun hC => and_congr Iff.rfl ?_
  rw [alternatingSum_toOther, alternatingSum_toOther, mul_comm,
    show C.toOther.weylVector = C.rho from rfl,
    ← hC.weylAlternant_rho_mul_weylCharacter l]
  exact mul_right_inj' hC.weylAlternant_rho_ne_zero

end Published.Links.WeylCharacter
