import Canon.Lemmas.InfinityCat.Operators.Retract

/-!
# Dualisable objects in the monoidal homotopy category

An object of the underlying infinity-category of a symmetric monoidal infinity-category is
dualisable exactly when its image in the symmetric monoidal category of objects over `{*, 1}` of
the homotopy category of operators has a dual.

## Main results

* `InfinityCat.Operators.isDualisable_iff_exactPairing`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- An object is dualisable if and only if it has a dual in the monoidal homotopy category. -/
theorem isDualisable_iff_exactPairing {x : (underlying C.proj : SSet.{u}) _⦋0⦌} :
    IsDualisable C.proj x ↔ ∃ y : Colours (isOperatorCategory_homotopyIndex C),
      Nonempty (ExactPairing ((underlyingToColours C).obj (Truncated.HomotopyCategory.mk x)) y) := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨_, nonempty_exactPairing_of_isDualPair (isOperatorCategory_homotopyIndex C) _
      ((underlyingToColours C).obj (Truncated.HomotopyCategory.mk y)) hy⟩
  · rintro ⟨a, ⟨p⟩⟩
    obtain ⟨v, hv⟩ := exists_fibreObj_eq C a.1 a.2
    refine ⟨v, ?_⟩
    rw [show Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) v.1 = a.1 from hv]
    exact isDualPair_of_exactPairing (isOperatorCategory_homotopyIndex C)
      ((underlyingToColours C).obj (Truncated.HomotopyCategory.mk x)) a

end Operators

end InfinityCat
