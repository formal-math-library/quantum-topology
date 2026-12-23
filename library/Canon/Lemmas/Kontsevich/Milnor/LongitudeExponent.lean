import Canon.Lemmas.Kontsevich.Milnor.AlgebraMain
import Canon.Lemmas.GroupTheory.LieClass
import Canon.Tangle.Longitude

/-!
# The class of a zero-framed longitude has no term in its own generator

The class in degree one of an element `g` of a free group is the sum of its letters: the
coefficient of a generator `A_j` in it is the exponent sum of `x_j` in `g`. For a word that
represents the zero-framed longitude of the `j`-th string this exponent sum vanishes, so the
class of the word, in every degree `k ≥ 1`, has no term `A_j`: in degree one by the exponent
sum, in the higher degrees because the class is a combination of brackets.

## Main results

* `FreeGroup.genCoeff_lieClass_one`: the coefficient of a generator in the class of degree one
  is the exponent sum.
* `TangleB.IsStringLink.IsZeroFramedLongitudeWord.genCoeff_lieClass`: the coefficient of `A_j`
  in the class of a zero-framed longitude word of the `j`-th string vanishes.
-/

namespace FreeGroup

open FreeLieAlgebra

variable {K : Type*} [Field K] [CharZero K] {X : Type*} [DecidableEq X]

/-- The coefficient of the generator `A_j` in the class of degree one of an element of the free
group is the exponent sum of the generator `x_j` in the element. -/
theorem genCoeff_lieClass_one (j : X) (g : FreeGroup X) :
    genCoeff K j (lieClass K 1 g) = ((Multiplicative.toAdd (FreeGroup.lift
      (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) g) : ℤ) : K) := by
  have key : ∃ ℓ, LeadsIn K X 1 g ℓ ∧ genCoeff K j ℓ = ((Multiplicative.toAdd (FreeGroup.lift
      (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) g) : ℤ) : K) := by
    induction g using FreeGroup.induction_on with
    | C1 => exact ⟨0, leadsIn_one 1, by rw [map_zero, _root_.map_one, toAdd_one, Int.cast_zero]⟩
    | of x =>
      refine ⟨_, leadsIn_of x, ?_⟩
      rw [genCoeff_of, lift_apply_of, toAdd_ofAdd]
      split_ifs <;> simp
    | inv_of x ih =>
      obtain ⟨ℓ, hℓ, h⟩ := ih
      exact ⟨_, hℓ.inv Nat.one_pos, by rw [map_neg, h, _root_.map_inv, toAdd_inv, Int.cast_neg]⟩
    | mul a b ha hb =>
      obtain ⟨ℓ, hℓ, h⟩ := ha
      obtain ⟨ℓ', hℓ', h'⟩ := hb
      exact ⟨_, hℓ.mul Nat.one_pos hℓ',
        by rw [map_add, h, h', _root_.map_mul, toAdd_mul, Int.cast_add]⟩
  obtain ⟨ℓ, hℓ, h⟩ := key
  rw [hℓ.lieClass_eq, h]

/-- The class, in a degree `k ≥ 1`, of an element of the free group in which the generator
`x_j` has exponent sum zero has no term in the generator `A_j`. -/
theorem genCoeff_lieClass_eq_zero {k : ℕ} (hk : 1 ≤ k) (j : X) {g : FreeGroup X}
    (hg : FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) g = 1) :
    genCoeff K j (lieClass K k g) = 0 := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [genCoeff_lieClass_one, hg, toAdd_one, Int.cast_zero]
  · exact genCoeff_eq_zero_of_mem_gradedPart j hk (lieClass_mem k g)

end FreeGroup

namespace TangleB.IsStringLink.IsZeroFramedLongitudeWord

variable {n : ℕ} {L : TangleB n 0} {p : Fin n → ℝ} {hL : L.IsStringLink p}

/-- The class, in a degree `k ≥ 1`, of a word that represents the zero-framed longitude of the
`j`-th string has no term in the generator `A_j`. -/
theorem genCoeff_lieClass {k l : ℕ} {j : Fin n} {w : FreeGroup (Fin n)}
    (hw : hL.IsZeroFramedLongitudeWord l j w) (hk : 1 ≤ k) :
    FreeLieAlgebra.genCoeff ℂ j (FreeGroup.lieClass ℂ k w) = 0 :=
  FreeGroup.genCoeff_lieClass_eq_zero hk j hw.1

end TangleB.IsStringLink.IsZeroFramedLongitudeWord
