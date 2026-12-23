import Canon.Lemmas.Links.Proofs.QuantumGroup.FiniteWeylGroup
import Canon.Lemmas.Links.Proofs.QuantumGroup.WeylCharacter
import Canon.Lemmas.RootSystem.AdamsExpansion
import Canon.Lemmas.RootSystem.WeylMultiplicityCount
import Canon.Other.Proofs.QuantumGroup.TensorMultiplicity

/-!
# Weyl characters and tensor product multiplicities of the two kinds of Cartan datum

The library has two structures of Cartan data, `QuantumGroup.CartanDatum` and `Canon.CartanDatum`,
with the same fields; `QuantumGroup.CartanDatum.toOther` is the bijection between them. For each of
them it defines the Weyl character of a weight and the multiplicities of the irreducible modules in
a tensor product of two of them. `Canon.CartanDatum.weylCharacter` is the solution of Weyl's formula
for a dominant weight and `QuantumGroup.CartanDatum.weylCharacter` is a quotient of two alternating
sums; `Canon.CartanDatum.tensorMultiplicity` is the expansion of a product of two Weyl characters
and `QuantumGroup.CartanDatum.tensorMultiplicity` is an alternating sum of weight multiplicities.

## Main results

* `Published.Links.TensorMultiplicity.weylCharacter_toOther`: the Weyl characters of a dominant
  weight agree, and `Canon.CartanDatum.weylCharacter` is zero at the other weights.
* `Published.Links.TensorMultiplicity.tensorMultiplicity_toOther`: the multiplicities agree for all
  weights.
-/

noncomputable section

namespace Published.Links.TensorMultiplicity

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The Weyl characters of a datum that is not of finite type are zero. -/
theorem weylCharacter_eq_zero_of_not_isFiniteType (hC : ¬ C.IsFiniteType) (x : I → ℤ) :
    C.weylCharacter x = 0 := by
  have : Infinite C.weylGroup :=
    not_finite_iff_infinite.1 fun h => hC FiniteWeylGroup.isFiniteType_of_finite_weylGroup
  refine dif_neg fun h => h.1 (finsum_of_infinite_support ?_)
  rw [Function.support_eq_univ fun _ => AddMonoidAlgebra.single_eq_zero.not.2 (Units.ne_zero _)]
  exact Set.infinite_univ

/-- The Weyl character `Canon.CartanDatum.weylCharacter` of a dominant weight is the Weyl character
`QuantumGroup.CartanDatum.weylCharacter`, for every Cartan datum on a finite index set; it is zero
at the weights that are not dominant. -/
theorem weylCharacter_toOther (x : I → ℤ) :
    C.toOther.weylCharacter x = if C.IsDominant x then C.weylCharacter x else 0 := by
  unfold Canon.CartanDatum.weylCharacter
  by_cases h : ∃ χ, C.toOther.IsWeylCharacter x χ
  · obtain ⟨-, hx, h'⟩ := (WeylCharacter.isWeylCharacter_toOther_iff C x _).1 h.choose_spec
    rw [dif_pos h, if_pos hx, h']
  · rw [dif_neg h]
    split_ifs with hx
    · exact (weylCharacter_eq_zero_of_not_isFiniteType C (fun hC =>
        h ⟨_, (WeylCharacter.isWeylCharacter_toOther_iff C x _).2 ⟨hC, hx, rfl⟩⟩) x).symm
    · rfl

variable {C}

/-- In finite type the coefficient of a Weyl character in a combination of Weyl characters of
dominant weights is its multiplicity there. -/
theorem apply_eq_weylMultiplicity (hC : C.IsFiniteType) {c : (I → ℤ) →₀ ℤ}
    (hc : ∀ κ ∈ c.support, C.IsDominant κ) (z : I → ℤ) :
    c z = C.weylMultiplicity (c.sum fun κ n => n • C.weylCharacter κ) z := by
  classical
  let f : AddMonoidAlgebra ℤ (I → ℤ) →+ ℤ :=
    ⟨⟨fun E => C.weylMultiplicity E z, C.weylMultiplicity_zero z⟩,
      fun E E' => C.weylMultiplicity_add E E' z⟩
  have h (κ : I → ℤ) (hκ : κ ∈ c.support) :
      f (c κ • C.weylCharacter κ) = if κ = z then c κ else 0 := by
    rw [map_zsmul]
    change c κ • C.weylMultiplicity (C.weylCharacter κ) z = _
    rw [hC.weylMultiplicity_weylCharacter (hc κ hκ), smul_ite, smul_zero, smul_eq_mul, mul_one]
  change c z = f (∑ κ ∈ c.support, c κ • C.weylCharacter κ)
  rw [map_sum, Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs with hz
  · rfl
  · exact Finsupp.notMem_support_iff.1 hz

variable (C)

/-- The multiplicity `Canon.CartanDatum.tensorMultiplicity`, a coefficient of the expansion of a
product of two Weyl characters in Weyl characters, is the multiplicity
`QuantumGroup.CartanDatum.tensorMultiplicity`, given by Racah's alternating sum, for every Cartan
datum on a finite index set and all weights. -/
theorem tensorMultiplicity_toOther (x y z : I → ℤ) :
    C.toOther.tensorMultiplicity x y z = C.tensorMultiplicity x y z := by
  by_cases hC : C.IsFiniteType
  swap
  · rw [Canon.CartanDatum.tensorMultiplicity,
      dif_neg fun ⟨_, h⟩ => hC ((WeylCharacter.isFiniteType_toOther_iff C).1 h.1),
      CartanDatum.tensorMultiplicity, weylCharacter_eq_zero_of_not_isFiniteType C hC]
    simp
  -- combinations of Weyl characters of dominant weights are the same in both forms
  have hsum (c : (I → ℤ) →₀ ℤ) (hc : ∀ κ ∈ c.support, C.IsDominant κ) :
      (c.sum fun κ n => n • C.toOther.weylCharacter κ) = c.sum fun κ n => n • C.weylCharacter κ :=
    Finsupp.sum_congr fun κ hκ => by rw [weylCharacter_toOther, if_pos (hc κ hκ)]
  have hinv (w : C.weylGroup) (x : I → ℤ) :
      AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) (C.toOther.weylCharacter x) =
        C.toOther.weylCharacter x := by
    rw [weylCharacter_toOther]
    split_ifs
    · exact C.mapDomain_weylCharacter w x
    · exact AddMonoidAlgebra.mapDomain_zero _
  obtain ⟨c, hc, he⟩ := hC.exists_eq_sum_smul_weylCharacter
    (E := C.toOther.weylCharacter x * C.toOther.weylCharacter y)
    fun w => by rw [AddMonoidAlgebra.mapDomain_mul, hinv, hinv]
  have h : ∃ c : (I → ℤ) →₀ ℤ, C.toOther.IsFiniteType ∧
      (∀ κ ∈ c.support, C.toOther.weightLattice.IsDominant κ) ∧
      C.toOther.weylCharacter x * C.toOther.weylCharacter y =
        c.sum fun κ n => n • C.toOther.weylCharacter κ :=
    ⟨c, C.isFiniteType_toOther hC, hc, he.trans (hsum c hc).symm⟩
  rw [Canon.CartanDatum.tensorMultiplicity, dif_pos h,
    apply_eq_weylMultiplicity hC h.choose_spec.2.1, ← hsum _ h.choose_spec.2.1,
    ← h.choose_spec.2.2, weylCharacter_toOther, weylCharacter_toOther]
  by_cases hx : C.IsDominant x
  · by_cases hy : C.IsDominant y
    · rw [if_pos hx, if_pos hy, C.weylMultiplicity_weylCharacter_mul hC hx hy]
    · rw [if_neg hy, mul_zero, C.weylMultiplicity_zero]
      exact (if_neg fun h => hy h.2.1).symm
  · rw [if_neg hx, zero_mul, C.weylMultiplicity_zero]
    exact (if_neg fun h => hx h.1).symm

end Published.Links.TensorMultiplicity
