import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.Operators.DualPairAdjunction
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Tensoring with a dualisable object keeps limits

In a symmetric monoidal infinity-category, tensoring with an object that has a dual is right
adjoint to tensoring with the dual, so it keeps limits of every shape: its opposite keeps colimits.

See more: Lurie, *Higher algebra*, Section 4.6.1.

## Main results

* `InfinityCat.Operators.exists_leftAdjoint_of_isDualisable`: the left adjoint.
* `InfinityCat.Operators.preservesColimitsOfShape_op_of_isDualisable`: limits are kept.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The opposite of a right adjoint preserves colimits of every shape. -/
theorem Adjunction.preservesColimitsOfShape_op {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Adjunction F G) (K : SSet.{u}) :
    PreservesColimitsOfShape K (SSet.opFunctor.map G.hom) :=
  fun _ _ h => adj.op.isColimitCocone_comp h

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
  {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : IsDualisable C.proj x)

include hT hx

/-- Tensoring with a dualisable object is right adjoint to tensoring with a dual. -/
theorem exists_leftAdjoint_of_isDualisable :
    ∃ d : (underlying C.proj : SSet.{u}) _⦋0⦌,
      Nonempty (InfinityCat.Adjunction (C := C.underlyingQCat) (D := C.underlyingQCat)
        (ObjectProperty.homMk (lift (SSet.const d) (𝟙 _) ≫ T))
        (ObjectProperty.homMk (lift (SSet.const x) (𝟙 _) ≫ T))) := by
  obtain ⟨y, ⟨p⟩⟩ := isDualisable_iff_exactPairing.1 hx
  obtain ⟨d, hd⟩ := Truncated.HomotopyCategory.mk_surjective
    ((underlyingToColours C).objPreimage y)
  let i : objColour d ≅ y := eqToIso (congrArg (underlyingToColours C).obj hd) ≪≫
    (underlyingToColours C).objObjPreimageIso y
  let : ExactPairing (objColour x) y := p
  let : ExactPairing (objColour x) (objColour d) := exactPairingCongrRight i
  exact ⟨d, exists_adjunction_of_exactPairing hT d x⟩

/-- **Tensoring with a dualisable object keeps limits of every shape**: its opposite keeps
colimits. -/
theorem preservesColimitsOfShape_op_of_isDualisable (K : SSet.{u}) :
    PreservesColimitsOfShape K (SSet.opFunctor.map (lift (SSet.const x) (𝟙 _) ≫ T)) := by
  obtain ⟨_, ⟨adj⟩⟩ := exists_leftAdjoint_of_isDualisable hT hx
  exact adj.preservesColimitsOfShape_op K

end Operators

end InfinityCat
