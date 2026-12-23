import Canon.InfinityCat.Dualisable
import Canon.Lemmas.CategoryTheory.Monoidal.DualOfRetract
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.Operators.DualPair
import Canon.Lemmas.InfinityCat.Operators.ExactPairing
import Canon.Lemmas.InfinityCat.Operators.Homotopy

/-!
# Retracts of dualisable objects

If the homotopy category of the underlying infinity-category of a symmetric monoidal
infinity-category has split idempotents, a retract in it of a dualisable object is dualisable.
The homotopy category of the underlying infinity-category is the symmetric monoidal category of
the category of operators, where the dual is cut out by the mate of the idempotent.

See more: Lurie, *Higher algebra*, Section 4.6.1.

## Main results

* `InfinityCat.Operators.underlyingToColours C`: the comparison of homotopy categories.
* `InfinityCat.Operators.isDualisable_of_retract`: retracts of dualisable objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

namespace Operators

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The homotopy category of the underlying infinity-category as the category of the objects over
`{*, 1}`. -/
noncomputable def underlyingToColours :
    ((truncation 2).obj (underlying C.proj : SSet.{u})).HomotopyCategory ⥤
      Colours (isOperatorCategory_homotopyIndex C) :=
  fibreToFiber (projNerve C) (NFin.pt 1)

instance isEquivalence_underlyingToColours : (underlyingToColours C).IsEquivalence :=
  have : InnerFibration (projNerve C) := C.isSymmetricMonoidal.isCoCartesianFibration.1
  isEquivalence_fibreToFiber (projNerve C) (NFin.pt 1)

theorem underlyingToColours_obj_val (x : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    ((underlyingToColours C).obj (Truncated.HomotopyCategory.mk x)).1 =
      Truncated.HomotopyCategory.mk x.1 :=
  rfl

variable {C}

/-- A retract of a dualisable object is dualisable, idempotents being split. -/
theorem isDualisable_of_retract
    [IsIdempotentComplete ((truncation 2).obj (underlying C.proj : SSet.{u})).HomotopyCategory]
    {x b : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (r : Retract
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlying C.proj : SSet.{u})) x)
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlying C.proj : SSet.{u})) b))
    (hb : IsDualisable C.proj b) : IsDualisable C.proj x := by
  let F := underlyingToColours C
  have : IsIdempotentComplete (Colours (isOperatorCategory_homotopyIndex C)) :=
    (Idempotents.isIdempotentComplete_iff_of_equivalence F.asEquivalence).1 inferInstance
  obtain ⟨y, hy⟩ := hb
  obtain ⟨h⟩ := nonempty_exactPairing_of_isDualPair (isOperatorCategory_homotopyIndex C)
    (F.obj (Truncated.HomotopyCategory.mk b)) (F.obj (Truncated.HomotopyCategory.mk y)) hy
  obtain ⟨a', ⟨p⟩⟩ := exists_exactPairing_of_retract (r.map F)
    (F.obj (Truncated.HomotopyCategory.mk y))
  obtain ⟨v, hv⟩ := exists_fibreObj_eq C a'.1 a'.2
  refine ⟨v, ?_⟩
  rw [show Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) v.1 = a'.1 from hv]
  exact isDualPair_of_exactPairing (isOperatorCategory_homotopyIndex C)
    (F.obj (Truncated.HomotopyCategory.mk x)) a'

end Operators

end InfinityCat
