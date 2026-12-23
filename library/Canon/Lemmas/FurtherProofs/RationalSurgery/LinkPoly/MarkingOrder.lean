/-
The order in time of the passages of a component of a marked diagram.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.DescentValue

/-!
# The cycle order of a marking

A marking `t` of an oriented diagram gives a time to every passage of a strand through a
crossing. Along a component, that is, along a cycle of `LinkPoly.Descent.nextPass`, the time
rises from each passage to the next, except at one place, where it falls from the last passage
of the component to the first. Hence the order of the passages of a component in time is their
cyclic order cut at one place:

* `LinkPoly.Descent.IsMarking.not_between`: where the time rises from a passage to the next, no
  passage of the component lies strictly between the two;
* `LinkPoly.Descent.IsMarking.next_lt_of_lt`: a passage later than `i`, other than the next
  passage after `i`, is later than that one;
* `LinkPoly.Descent.IsMarking.le_of_not_lt`: the passage at which the time falls is the last of
  its component, and the next one is the first.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace Descent

open _root_.Diagram PD

/-- Following a strand through any number of passages, forwards or backwards, leads from a dart
at which it arrives to a dart at which it arrives, and from a dart at which it leaves to a dart
at which it leaves. -/
theorem out_zpow_nextPass {D : PD} (o : D.Orientation) (k : ℤ) (i : D.Dart) :
    o.out ((nextPass D ^ k) i) = o.out i := by
  induction k using Int.induction_on generalizing i with
  | zero => rw [zpow_zero, Equiv.Perm.one_apply]
  | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, out_nextPass]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    exact (out_nextPass o _).symm.trans (congrArg o.out ((nextPass D).apply_symm_apply i))

/-- The strands arrive at all darts of a cycle of `nextPass`, or leave at all of them. -/
theorem out_of_sameCycle {D : PD} (o : D.Orientation) {i j : D.Dart}
    (h : (nextPass D).SameCycle i j) : o.out j = o.out i := by
  obtain ⟨k, rfl⟩ := h
  exact out_zpow_nextPass o k i

/-- Where the time rises from a passage `i` to the next, no passage `j` of the component lies
strictly between the two; stated for the pairs `i`, `j` for which the sum of the times of `j`
and of the next passage after `i` is `N`, for an induction on `N`. -/
theorem IsMarking.not_between_of_add_eq {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ}
    (ht : IsMarking X t) (N : ℕ) (i j : X.1.Dart) (hi : X.2.out i = false)
    (hlt : t i < t (nextPass X.1 i)) (hc : (nextPass X.1).SameCycle i j)
    (hN : t (nextPass X.1 i) + t j = N) : t j ≤ t i ∨ t (nextPass X.1 i) ≤ t j := by
  induction N using Nat.strong_induction_on generalizing i j with
  | _ N ih =>
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have hc' : (nextPass X.1).SameCycle i ((nextPass X.1).symm j) :=
      Equiv.Perm.sameCycle_symm_apply_right.mpr hc
    have hj' : X.2.out ((nextPass X.1).symm j) = false := (out_of_sameCycle X.2 hc').trans hi
    have hfj : nextPass X.1 ((nextPass X.1).symm j) = j := (nextPass X.1).apply_symm_apply j
    rcases ht.step _ hj' with h | h
    · rcases lt_trichotomy (t i) (t ((nextPass X.1).symm j)) with h1 | h1 | h1
      · rw [hfj] at h
        rcases ih _ (by omega) i _ hi hlt hc' rfl with h2 | h2 <;> omega
      · rw [ht.injective i _ hi hj' h1, hfj] at hcon
        exact lt_irrefl _ hcon.2
      · have h2 := ih (t (nextPass X.1 ((nextPass X.1).symm j)) + t i) (by rw [hfj]; omega) _ i
          hj' h hc'.symm rfl
        rw [hfj] at h2
        omega
    · have h1 := (h i hc'.symm).1
      rw [hfj] at h1
      omega

/-- Where the time rises from a passage to the next, no passage of the component lies strictly
between the two. -/
theorem IsMarking.not_between {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ}
    (ht : IsMarking X t) {i j : X.1.Dart} (hi : X.2.out i = false)
    (hlt : t i < t (nextPass X.1 i)) (hc : (nextPass X.1).SameCycle i j) :
    t j ≤ t i ∨ t (nextPass X.1 i) ≤ t j :=
  ht.not_between_of_add_eq _ i j hi hlt hc rfl

/-- A passage later than `i` is later than the next passage after `i`, unless it is that
passage or the time falls after `i`. -/
theorem IsMarking.next_lt_of_lt {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ}
    (ht : IsMarking X t) {i k : X.1.Dart} (hi : X.2.out i = false) (hk : X.2.out k = false)
    (hlt : t i < t (nextPass X.1 i)) (hik : t i < t k) (hne : nextPass X.1 i ≠ k) :
    t (nextPass X.1 i) < t k := by
  have hn : X.2.out (nextPass X.1 i) = false := (out_nextPass X.2 i).trans hi
  by_cases hc : (nextPass X.1).SameCycle i k
  · rcases ht.not_between hi hlt hc with h | h
    · omega
    · exact lt_of_le_of_ne h fun h' => hne (ht.injective _ _ hn hk h')
  · exact ht.separated i k hi hk hc hik _ k
      (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))
      (Equiv.Perm.SameCycle.refl _ _)

/-- The passage at which the time falls is the last of its component and the next one is the
first. -/
theorem IsMarking.le_of_not_lt {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ}
    (ht : IsMarking X t) {i j : X.1.Dart} (hi : X.2.out i = false)
    (hlt : ¬ t i < t (nextPass X.1 i)) (hc : (nextPass X.1).SameCycle i j) :
    t (nextPass X.1 i) ≤ t j ∧ t j ≤ t i :=
  (ht.step i hi).resolve_left hlt j hc

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
