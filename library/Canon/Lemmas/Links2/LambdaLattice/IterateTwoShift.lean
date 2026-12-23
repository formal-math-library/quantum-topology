/-
The iterates of the 2-shift of a λ-lattice.
-/
import Canon.Lemmas.LambdaLattice.Shift
import Canon.Lemmas.LambdaLattice.ToCommutingSquares
import Canon.Published2.LambdaLattice.TwoShift

/-!
# The iterates of the 2-shift of a λ-lattice

The 2-shift applied `m` times is an isomorphism of `A i j` onto `A (i + 2 m) (j + 2 m)`. For a
tracial λ-lattice it is a restriction of an endomorphism of the union of the algebras.

## Main definition

* `Published2.LambdaLattice.iterateTwoShift L hij m`: this isomorphism.

## Main results

* `Published2.LambdaLattice.coe_twoShift`: the 2-shift of a tracial λ-lattice.
* `Published2.LambdaLattice.coe_iterateTwoShift`: its iterates.
-/

namespace Published2.LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The 2-shift of a λ-lattice, applied `m` times: an isomorphism of star-algebras of `A i j` onto
`A (i + 2 m) (j + 2 m)`. -/
noncomputable def iterateTwoShift (L : CommutingSquareLattice 𝔄) {i j : ℕ} (hij : i ≤ j) :
    (m : ℕ) → L.alg i j ≃⋆ₐ[ℂ] L.alg (i + 2 * m) (j + 2 * m)
  | 0 => StarAlgEquiv.refl ℂ _
  | m + 1 => (iterateTwoShift L hij m).trans (twoShift L (Nat.add_le_add_right hij (2 * m)))

/-- The 2-shift of a tracial λ-lattice is the shift of its union. -/
theorem coe_twoShift {L : LambdaLattice 𝔄} {i j : ℕ} (hij : i ≤ j)
    (x : L.toCommutingSquareLattice.alg i j) :
    (twoShift L.toCommutingSquareLattice hij x : 𝔄) = L.shift x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hw : ∀ k, L.asc i k = jonesWord L.toCommutingSquareLattice i (i + k) := by
    intro k
    induction k with
    | zero => exact jonesWord_self.symm
    | succ k ih =>
      rw [L.asc_succ, ih]
      exact (jonesWord_succ (Nat.le_add_right i k)).symm
  refine (L.shift_eq x.2 ⟨(twoShift L.toCommutingSquareLattice hij x).2, ?_⟩).symm
  rw [hw]
  exact slide_mul_jonesWord hij x

/-- The iterates of the 2-shift of a tracial λ-lattice. -/
theorem coe_iterateTwoShift {L : LambdaLattice 𝔄} {i j : ℕ} (hij : i ≤ j) (m : ℕ)
    (x : L.toCommutingSquareLattice.alg i j) :
    (iterateTwoShift L.toCommutingSquareLattice hij m x : 𝔄) = L.shift^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact coe_twoShift (Nat.add_le_add_right hij (2 * m)) _

end Published2.LambdaLattice
