import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Finite
import Canon.Published2.Cluster.TropicalMutation

/-!
# The labels of theta functions under a mutation

The proof on Donaldson–Thomas transformations changes the labels of the theta functions of a seed
with principal coefficients by a formula for each coordinate when the seed is mutated.  This is the
official tropical basic mutation of the lattice of the labels, followed by the passage to the
coordinates of the mutated seed.

## Main results

* `Published2.Links.ThetaMutation.thetaMutation_eq`: the change of the labels.
* `Published2.Links.ThetaMutation.forall_thetaMutation_eq_iff`: for which matrices it holds.
* `Published2.Links.ThetaMutation.mutatedCoord_mutatedCoord`: the passage to the coordinates of the
  mutated seed is an automorphism.
-/

open GarsideBaxter.DonaldsonThomas Published2.TropicalMutation

namespace Published2.Links.ThetaMutation

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The coordinates of a label in the seed mutated at `k`, from those in the seed with the exchange
matrix `η` and principal coefficients. -/
def mutatedCoord (η : Matrix J J ℤ) (k : J) : (J ⊕ J → ℤ) →+ (J ⊕ J → ℤ) :=
  AddMonoidHom.mk' (fun x => Sum.elim
    (fun a => if a = k then -x (.inl k) else x (.inl a) + max (-η k a) 0 * x (.inl k))
    fun a => if a = k then -x (.inr k) + ∑ j, max (η j k) 0 * x (.inr j) else x (.inr a))
    fun x y => by
      ext (a | a) <;> by_cases ha : a = k <;> simp [ha, mul_add, Finset.sum_add_distrib] <;> ring

omit [DecidableEq J] in
/-- The sum in the last formula does not depend on the coordinate at `k`. -/
theorem sum_max_mul_eq {η : Matrix J J ℤ} {k : J} (h : η k k = 0) {x y : J → ℤ}
    (hxy : ∀ j ≠ k, x j = y j) : ∑ j, max (η j k) 0 * x j = ∑ j, max (η j k) 0 * y j :=
  Finset.sum_congr rfl fun j _ => by
    rcases eq_or_ne j k with rfl | hj
    · simp [h]
    · rw [hxy j hj]

/-- The change of coordinates is its own inverse. -/
theorem mutatedCoord_mutatedCoord {η : Matrix J J ℤ} {k : J} (h : η k k = 0) (x : J ⊕ J → ℤ) :
    mutatedCoord η k (mutatedCoord η k x) = x := by
  ext (a | a) <;> by_cases ha : a = k
  · simp [mutatedCoord, ha]
  · simp [mutatedCoord, ha]
  · have hs := sum_max_mul_eq h (x := fun j => mutatedCoord η k x (.inr j))
      (y := fun j => x (.inr j)) fun j hj => if_neg hj
    subst ha
    refine (if_pos rfl).trans ?_
    rw [hs]
    simp [mutatedCoord]
  · simp [mutatedCoord, ha]

/-- **Labels of theta functions.**  The label of a theta function after a mutation is its image
under the official tropical basic mutation, in the coordinates of the mutated seed. -/
theorem thetaMutation_eq {η : Matrix J J ℤ} {k : J} (h : η k k = 0) (g : J ⊕ J → ℤ) :
    thetaMutation η k g = mutatedCoord η k
      (basic (Sum.elim (η k) (Pi.single k 1)) (Pi.evalAddMonoidHom _ (Sum.inl k)) g) := by
  set x := basic (Sum.elim (η k) (Pi.single k 1)) (Pi.evalAddMonoidHom _ (Sum.inl k)) g
  have hl : ∀ a, x (.inl a) = g (.inl a) + max (g (.inl k)) 0 * η k a := fun a => rfl
  have hr : ∀ a, x (.inr a) = g (.inr a) + max (g (.inl k)) 0 * (Pi.single k 1 : J → ℤ) a :=
    fun a => rfl
  ext (a | a) <;> by_cases ha : a = k
  · simp [thetaMutation, mutatedCoord, ha, hl, h]
  · simp only [thetaMutation, mutatedCoord, AddMonoidHom.mk'_apply, Sum.elim_inl, ha, if_false, hl,
      h]
    linear_combination g (.inl k) * max_zero_sub_max_neg_zero_eq_self (η k a) -
      η k a * max_zero_sub_max_neg_zero_eq_self (g (.inl k))
  · have hs := sum_max_mul_eq h (x := fun j => x (.inr j)) (y := fun j => g (.inr j)) fun j hj => by
      rw [hr, Pi.single_eq_of_ne hj, mul_zero, add_zero]
    simp only [thetaMutation, mutatedCoord, AddMonoidHom.mk'_apply, Sum.elim_inr, ha, if_true, hs]
    rw [hr, Pi.single_eq_same]
    ring
  · simp [thetaMutation, mutatedCoord, ha, hr]

/-- The two changes agree on all labels exactly if the entry of the matrix at `k` in the diagonal is
zero, as it is for the exchange matrix of a seed. -/
theorem forall_thetaMutation_eq_iff {η : Matrix J J ℤ} {k : J} :
    (∀ g : J ⊕ J → ℤ, thetaMutation η k g = mutatedCoord η k
      (basic (Sum.elim (η k) (Pi.single k 1)) (Pi.evalAddMonoidHom _ (Sum.inl k)) g)) ↔
        η k k = 0 := by
  refine ⟨fun h => ?_, thetaMutation_eq⟩
  have h := congrFun (h (Pi.single (.inl k) 1)) (.inl k)
  simpa [thetaMutation, mutatedCoord, basic] using h

end Published2.Links.ThetaMutation
