/-
The sign of an operator along a path on which the given operators are equal.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Comparable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# Signs along constant operators

An orientation of a family of operators gives a sign to each invertible operator with a border.  It
is the same for all members of a path along which the operators do not change.

## Main result

* `FurtherProofs.InstantonKnot.Orientation.sign_eq_of_eq`
-/

namespace FurtherProofs.InstantonKnot

/-- The sign of an operator does not change where the given operators do not change. -/
theorem Orientation.sign_eq_of_eq {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [TopologicalSpace Z] {D : Z → X →L[ℝ] Y} (o : Orientation D) {f : ℝ → Z} (hf : Continuous f)
    {D₀ : X →L[ℝ] Y} (h : ∀ t, D (f t) = D₀) (t s : ℝ) {p q : ℕ}
    {S : X × (Fin p → ℝ) →L[ℝ] Y × (Fin q → ℝ)} (hS : corner S = D₀) (hi : S.IsInvertible) :
    o.sign (f t) S = o.sign (f s) S := by
  have h1 := (o.comap hf).sign_eq_mul_sign (z := t) (z' := s)
    (continuous_const.congr fun t => (h t).symm)
    (fun t s => by
      rw [h, h, sub_self]
      exact zero_mem _) (hS.trans (h t).symm) (hS.trans (h s).symm) hi hi
  rw [sign_self, mul_one] at h1
  exact h1.symm

end FurtherProofs.InstantonKnot
