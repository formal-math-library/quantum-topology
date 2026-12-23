import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact

/-!
# Tensor products of dualisable objects

The tensor product of two dualisable objects of a symmetric monoidal infinity-category is
dualisable, with the tensor product of the duals in the opposite order as a dual.

See more: Lurie, *Higher algebra*, Section 4.6.1.

## Main results

* `InfinityCat.Operators.isDualisable_app_lift_tensor`: the statement, for values of two maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- If two maps have dualisable values at a vertex, so does their tensor product. -/
theorem isDualisable_app_lift_tensor {K : SSet.{u}}
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
    (p q : K ⟶ (underlying C.proj : SSet.{u})) (z : K _⦋0⦌)
    (hp : IsDualisable C.proj (p.app _ z)) (hq : IsDualisable C.proj (q.app _ z)) :
    IsDualisable C.proj ((lift p q ≫ T).app _ z) := by
  let hP := isOperatorCategory_homotopyIndex C
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hq
  obtain ⟨hpx⟩ := nonempty_exactPairing_of_isDualPair hP (objColour (p.app _ z)) (objColour x) hx
  obtain ⟨hqy⟩ := nonempty_exactPairing_of_isDualPair hP (objColour (q.app _ z)) (objColour y) hy
  obtain ⟨i⟩ := nonempty_tensor_objColour_iso hT p q z
  let a' : Colours hP := objColour y ⊗ objColour x
  obtain ⟨v, hv⟩ := exists_fibreObj_eq C a'.1 a'.2
  refine ⟨v, ?_⟩
  rw [show Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) v.1 = a'.1 from hv]
  let _ : ExactPairing (objColour ((lift p q ≫ T).app _ z)) a' := exactPairingCongrLeft i.symm
  exact isDualPair_of_exactPairing hP (objColour ((lift p q ≫ T).app _ z)) a'

end Operators

end InfinityCat
