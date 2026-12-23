/-
Families over all indices, one index first.
-/
import Mathlib.Logic.Function.Basic

/-!
# One index first

## Main definition

* `FurtherProofs.InstantonKnot.joinAt k a b`: a family over all indices from its part at `k` and
  its part at the others.

## Main results

* `FurtherProofs.InstantonKnot.joinAt_eq_update`: the part at one index changes.
* `FurtherProofs.InstantonKnot.forall_joinAt`: properties of all parts.
-/

open Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {κ : Type*} {X : κ → Type*} {k : κ}

open Classical in
/-- A family over all indices from its part at `k` and its part at the others. -/
def joinAt (k : κ) (a : X k) (b : ∀ j : {j // j ≠ k}, X j) (j : κ) : X j :=
  if h : j = k then h ▸ a else b ⟨j, h⟩

theorem joinAt_self (a : X k) (b : ∀ j : {j // j ≠ k}, X j) : joinAt k a b k = a :=
  dif_pos rfl

theorem joinAt_of_ne (a : X k) (b : ∀ j : {j // j ≠ k}, X j) (j : {j // j ≠ k}) :
    joinAt k a b j = b j :=
  dif_neg j.2

open Classical in
theorem joinAt_eq_update (a : X k) (x : ∀ j, X j) : joinAt k a (fun j => x j) = update x k a := by
  funext j
  rcases eq_or_ne j k with rfl | hj
  · rw [joinAt_self, update_self]
  · rw [update_of_ne hj]
    exact joinAt_of_ne a (fun j : {j // j ≠ k} => x j) ⟨j, hj⟩

theorem joinAt_eq_self (x : ∀ j, X j) : joinAt k (x k) (fun j => x j) = x := by
  classical
  rw [joinAt_eq_update, update_eq_self]

/-- A property of all indices, one of them first. -/
theorem forall_joinAt {a : X k} {b : ∀ j : {j // j ≠ k}, X j} {p : ∀ j, X j → Prop} :
    (∀ j, p j (joinAt k a b j)) ↔ p k a ∧ ∀ j : {j // j ≠ k}, p j (b j) := by
  refine ⟨fun h => ⟨?_, fun j => ?_⟩, fun ⟨h1, h2⟩ j => ?_⟩
  · simpa only [joinAt_self] using h k
  · simpa only [joinAt_of_ne] using h j
  · rcases eq_or_ne j k with rfl | hj
    · rwa [joinAt_self]
    · exact (joinAt_of_ne a b ⟨j, hj⟩).symm ▸ h2 ⟨j, hj⟩

end FurtherProofs.InstantonKnot
