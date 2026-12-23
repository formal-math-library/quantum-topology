import Canon.InfinityCat.TStructure

/-!
# Degree parts of a pair of classes through inverse shifts

`D≥-n` consists of the objects whose shift by `n` is connective, and likewise for `D≤-n`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {C : SSet.{u}} {x y : C _⦋0⦌}

/-- Shifting by `-n` undoes shifting by `n`. -/
theorem isShift_neg_iff (n : ℤ) : IsShift C (-n) x y ↔ IsShift C n y x := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => exact ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩
    | succ m => exact Iff.rfl
  | negSucc m => exact Iff.rfl

/-- An object has degree at least `-n` when its shift by `n` is connective. -/
theorem mem_connectiveFrom_neg_iff (P : Set (C _⦋0⦌)) (n : ℤ) :
    x ∈ connectiveFrom C P (-n) ↔ ∃ y ∈ P, IsShift C n x y :=
  exists_congr fun _ => and_congr_right fun _ => isShift_neg_iff n

/-- An object has degree at most `-n` when its shift by `n` is coconnective. -/
theorem mem_coconnectiveUpTo_neg_iff (Q : Set (C _⦋0⦌)) (n : ℤ) :
    x ∈ coconnectiveUpTo C Q (-n) ↔ ∃ y ∈ Q, IsShift C n x y :=
  exists_congr fun _ => and_congr_right fun _ => isShift_neg_iff n

end InfinityCat
