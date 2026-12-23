import Canon.Lemmas.DerivedGeometry.SheafSuspensions
import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.LanglandsTheory.PerverseShift

/-!
# The values of shifts of crystals

Suspension raises the homology of the values of a crystal by one degree.

## Main results

* `MainEquivalence.PerverseExamples.valueVanishes_iff_of_isSuspension`
* `MainEquivalence.PerverseExamples.valueVanishes_iff_of_isShift`
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace MainEquivalence.PerverseExamples

variable {k : Type u} [Field k] [CharZero k]

/-- The homology of the values of a suspension is that of the crystal in one degree less. -/
theorem valueVanishes_iff_of_isSuspension {X : ClassicalPrestack k}
    {F G : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : InfinityCat.IsSuspension (Prestack.QCoh X.deRham : SSet.{u + 1}) F G)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ValueVanishes X G y (n + 1) ↔ ValueVanishes X F y n := by
  unfold ValueVanishes
  rw [Prestack.sectionValue_eq_underlyingEvaluation, Prestack.sectionValue_eq_underlyingEvaluation]
  exact SheafSuspensions.homologyVanishes_iff_of_isSuspension
    (SheafSuspensions.isSuspension_underlyingEvaluation y h) n

/-- The homology of the values of the shift by `n` is that of the crystal in `n` degrees less. -/
theorem valueVanishes_iff_of_isShift {X : ClassicalPrestack k}
    {F G : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (h : IsShift (Prestack.QCoh X.deRham : SSet.{u + 1}) n F G)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (m : ℤ) :
    ValueVanishes X G y m ↔ ValueVanishes X F y (m - n) := by
  have key (n : ℕ) {F G} (h : IsIteratedSuspension (Prestack.QCoh X.deRham : SSet.{u + 1}) n F G)
      (m : ℤ) : ValueVanishes X G y (m + n) ↔ ValueVanishes X F y m := by
    induction n generalizing F m with
    | zero =>
      have hr {F G : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌} (e : hoObj F ≅ hoObj G)
          (hG : ValueVanishes X G y m) : ValueVanishes X F y m := by
        unfold ValueVanishes at hG ⊢
        rw [Prestack.sectionValue_eq_underlyingEvaluation] at hG ⊢
        exact forall_tupleOf_of_retract (e.retract.map
          (hoFunctor.map (Prestack.underlyingEvaluation X.deRham y)).toFunctor)
          (fun M => M.HomologyVanishes m) (fun g g' hg hN => hN.of_maps g g' hg) hG
      obtain ⟨e⟩ := h
      rw [Nat.cast_zero, add_zero]
      exact ⟨hr e, hr e.symm⟩
    | succ n ih =>
      obtain ⟨Z, hZ, h⟩ := h
      rw [← valueVanishes_iff_of_isSuspension hZ, ← ih h, Nat.cast_succ, add_assoc, add_comm 1]
  cases n with
  | ofNat n =>
    have := key n h (m - n)
    rwa [sub_add_cancel] at this
  | negSucc n =>
    rw [Int.negSucc_eq, sub_neg_eq_add, ← Nat.cast_succ]
    exact (key (n + 1) h m).symm

end MainEquivalence.PerverseExamples

end
