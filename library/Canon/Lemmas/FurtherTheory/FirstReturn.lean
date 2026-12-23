/-
The first return of a permutation to a set of points, as a permutation of the set.
-/
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# First returns of a permutation

A permutation `f` of a finite type moves each point of a set `p` through points outside the set and
then back to it.  The first points of the set met in this way define a permutation of the set.  It
is found by a search of bounded length, so its values can be computed.

## Main definitions

* `FurtherTheory.firstReturn`: the permutation of the points of a set given by the first returns.

## Main results

* `FurtherTheory.exists_firstReturn_eq`: the first return is a positive iterate, and the iterates
  before it avoid the set.
-/

open Equiv Function

namespace FurtherTheory

variable {α : Type*} {p : α → Prop} [DecidablePred p]

/-- The first of the points `x, f x, …, f^[n] x` that lies in the set `p`, or the last of them if
there is none. -/
def firstIn (p : α → Prop) [DecidablePred p] (f : α → α) : ℕ → α → α
  | 0, x => x
  | n + 1, x => if p x then x else firstIn p f n (f x)

/-- If one of the iterates looked at lies in the set, the search ends at the first that does. -/
theorem exists_firstIn_eq (f : α → α) {n k : ℕ} {x : α} (hk : k ≤ n) (h : p (f^[k] x)) :
    ∃ j, firstIn p f n x = f^[j] x ∧ p (f^[j] x) ∧ ∀ i < j, ¬p (f^[i] x) := by
  induction n generalizing k x with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨0, rfl, h, by simp⟩
  | succ n ih =>
    by_cases hx : p x
    · exact ⟨0, by simp [firstIn, hx], hx, by simp⟩
    · obtain _ | k := k
      · exact absurd h hx
      · obtain ⟨j, h1, h2, h3⟩ := ih (k := k) (x := f x) (by omega) (by simpa using h)
        refine ⟨j + 1, by simpa [firstIn, hx] using h1, by simpa using h2, ?_⟩
        rintro (_ | i) hi
        · exact hx
        · exact h3 i (by omega)

variable [Fintype α]

/-- A point of a set comes back to the set after at most as many steps as there are points. -/
theorem exists_firstIn_apply (f : Perm α) {x : α} (hx : p x) :
    ∃ j, firstIn p f (Fintype.card α) (f x) = f^[j + 1] x ∧ p (f^[j + 1] x) ∧
      ∀ i < j, ¬p (f^[i + 1] x) := by
  have hpos : 0 < minimalPeriod f x :=
    minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts x)
  refine exists_firstIn_eq f (k := minimalPeriod f x - 1)
    ((Nat.sub_le _ _).trans minimalPeriod_le_card) ?_
  rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos, iterate_minimalPeriod]
  exact hx

/-- The first of the points `f x, f (f x), …` that lies in the set of `x`. -/
def returnTo (f : Perm α) (x : {x // p x}) : {x // p x} :=
  ⟨firstIn p f (Fintype.card α) (f x.1), by
    obtain ⟨j, h, hj, -⟩ := exists_firstIn_apply f x.2
    rwa [h]⟩

/-- Going back, the first return is undone. -/
theorem returnTo_symm_returnTo (f : Perm α) (x : {x // p x}) :
    returnTo f.symm (returnTo f x) = x := by
  obtain ⟨i, hi, -, hi'⟩ := exists_firstIn_apply f x.2
  obtain ⟨j, hj, hj', hj''⟩ := exists_firstIn_apply f.symm (returnTo f x).2
  have hback : ∀ k ≤ i + 1, f.symm^[k] (returnTo f x) = f^[i + 1 - k] x.1 := by
    intro k hk
    have : (returnTo f x : α) = f^[k] (f^[i + 1 - k] x.1) := by
      rw [← iterate_add_apply, Nat.add_sub_cancel' hk]
      exact hi
    rw [this]
    exact (LeftInverse.iterate f.symm_apply_apply k) _
  refine Subtype.ext (hj.trans ?_)
  obtain h | rfl | h := lt_trichotomy j i
  · exact absurd (hback (j + 1) (by omega) ▸ hj')
      (by rw [show i + 1 - (j + 1) = i - j - 1 + 1 by omega]; exact hi' _ (by omega))
  · rw [hback _ le_rfl, Nat.sub_self, iterate_zero_apply]
  · exact absurd (by rw [hback _ le_rfl, Nat.sub_self]; exact x.2) (hj'' i h)

/-- **The first return** of the permutation `f` to the set `p`: a point `x` of the set goes to the
first of `f x, f (f x), …` that lies in the set. -/
def firstReturn (f : Perm α) (p : α → Prop) [DecidablePred p] : Perm {x // p x} where
  toFun := returnTo f
  invFun := returnTo f.symm
  left_inv := returnTo_symm_returnTo f
  right_inv := returnTo_symm_returnTo f.symm

/-- The first return is a positive iterate, and the iterates before it avoid the set. -/
theorem exists_firstReturn_eq (f : Perm α) (x : {x // p x}) :
    ∃ j, (firstReturn f p x : α) = f^[j + 1] x ∧ ∀ i < j, ¬p (f^[i + 1] x) := by
  obtain ⟨j, h, -, hj⟩ := exists_firstIn_apply f x.2
  exact ⟨j, h, hj⟩

/-- A positive iterate in the set before which the iterates avoid the set is the first return. -/
theorem firstReturn_eq {f : Perm α} {x y : {x // p x}} {j : ℕ} (h : f^[j + 1] x = y.1)
    (hj : ∀ i < j, ¬p (f^[i + 1] x)) : firstReturn f p x = y := by
  obtain ⟨k, hk, hk'⟩ := exists_firstReturn_eq f x
  obtain hlt | rfl | hlt := lt_trichotomy k j
  · exact absurd (hk ▸ (firstReturn f p x).2) (hj k hlt)
  · exact Subtype.ext (hk.trans h)
  · exact absurd (h ▸ y.2) (hk' j hlt)

end FurtherTheory
