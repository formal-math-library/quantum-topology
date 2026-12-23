import Canon.HigherCat.LoopingAt
import Canon.Lemmas.HigherCat.KMonoidalLooping

/-!
# Monoidal Segal spaces as towers of deloopings

A k-monoidal Segal space is given by its k-fold delooping.  By Proposition 3.24 of Calaque and
Scheimbauer the same data form a tower of monoidal Segal spaces, each the loops of the next.  This
file proves one step of the tower: a Segal space is (k+1)-monoidal exactly when it is monoidal and
its loops are k-monoidal.

## Main results

* `HigherCat.IsKMonoidal.isJConnected_looping_iff`: looping lowers connectedness by one.
* `HigherCat.isKMonoidal_succ_iff`: one step of the tower.
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

variable {n k m : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The loops of a monoidal Segal space are `j`-connected exactly when the space is
(j+1)-connected. -/
theorem IsKMonoidal.isJConnected_looping_iff (h : IsKMonoidal 1 m X) (x : X.Obj) (j : ℕ) :
    IsJConnected j (X.looping x) ↔ IsJConnected (j + 1) X := by
  have e (i : Fin n) (K : Fin (n + 1) → SimplexCategory) :
      loopIndex 1 ((freezeFunctor i fun _ => ⦋1⦌).obj fun a => K a.succ) =
        (freezeFunctor i.succ fun _ => ⦋1⦌).obj K := by
    funext a
    refine Fin.cases ?_ (fun a => ?_) a
    · rw [freezeFunctor_obj_apply, if_pos (Fin.succ_pos i)]
      rfl
    · rw [freezeFunctor_obj_apply]
      simp only [Fin.succ_lt_succ_iff, Fin.succ_inj]
      exact freezeFunctor_obj_apply i (fun _ => ⦋1⦌) (fun a => K a.succ) a
  have t (i : Fin n) (K : Fin (n + 1) → SimplexCategory) :=
    isWeakEquivalence_toUnit_iff ((h.isHybrid_iteratedLooping x).2
      ((freezeFunctor i fun _ => ⦋1⦌).obj fun a => K a.succ))
  constructor
  · intro hj i hi K
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero fun h₀ : i = 0 => by simp [h₀] at hi
    rw [← e]
    exact (t i K).1 (hj i (by simpa using hi) _)
  · intro hj i hi K
    refine (t i (Fin.cons ⦋0⦌ K)).2 ?_
    rw [e]
    exact hj i.succ (by simpa using hi) _

/-- **`HigherCat.IsKMonoidal` step by step.**  A Segal space is (k+1)-monoidal m-hybrid exactly when
it is monoidal (m+k)-hybrid and its loops at an object form a k-monoidal m-hybrid Segal space. -/
theorem isKMonoidal_succ_iff (hk : k ≤ n) (x : X.Obj) :
    IsKMonoidal (k + 1) m X ↔ IsKMonoidal 1 (m + k) X ∧ IsKMonoidal k m (X.looping x) := by
  constructor
  · intro h
    have h₁ : IsKMonoidal 1 (m + k) X := by
      refine ⟨h.1, fun j hj i hi K => ?_⟩
      obtain rfl : i = 0 := Fin.ext (by simpa [hi] using hj)
      refine (isWeakEquivalence_toUnit_iff (h.1.1.2 0 (fun _ => ⦋1⦌) K)).1
        (isWeakEquivalence_toUnit_of_index_retract X (fun a => .inr ?_)
          (h.2 k rfl ⟨k, by omega⟩ rfl K))
      rw [freezeFunctor_obj_apply, if_neg (Fin.not_lt_zero a)]
      split <;> rfl
    refine ⟨h₁, (h₁.isHybrid_iteratedLooping x).1, fun j hj => ?_⟩
    subst hj
    exact (h₁.isJConnected_looping_iff x j).2 (h.2 _ rfl)
  · rintro ⟨h₁, h⟩
    refine ⟨h₁.1, fun j hj => ?_⟩
    obtain rfl : j = k := by omega
    cases j with
    | zero => exact h₁.2 0 rfl
    | succ j => exact (h₁.isJConnected_looping_iff x j).1 (h.2 j rfl)

end HigherCat
